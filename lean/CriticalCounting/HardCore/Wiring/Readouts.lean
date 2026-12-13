import CriticalCounting.HardCore.Product.Composite
import CriticalCounting.HardCore.Seeds.Forecast

/-!
# The common complex neighbourhood and the bounded analytic readouts used by the step

Paper, §2: "Here `f` is the current angle or a bounded analytic readout of the child angles, set
to zero on invalidity. ... The order is uniform for a fixed common complex neighborhood and
bound." and "On live rows `1 − (Y_t − 1)²` is the square of the analytic readout
`√(F(y)(2 − F(y)))`, since `F` maps `[0, 2]^d` into a compact subset of `(0, 2)`." and "Take fixed
rectangular complex contours around `[0, 2]` inside a domain of analyticity of `F`. For `z` on
their product let `R_i(z, y) = ∏_{j=i}^d (z_j − y_j)^{−1}` ... These are uniformly bounded
analytic readouts on a smaller neighborhood."

This file fixes the neighbourhood `Uread d ⊇ [0, 2]^d` (open) and the bound `Bread d` at which the
forecast theorem is invoked, and proves that the readouts used by `Product.StepInputs` belong to
`AnalyticReadout d (Uread d) (Bread d)`:

* `readoutFn d i x` (`= R_i(x, ·)`) for every contour point `x ∈ (∂R_d)^d` (`readoutFn_mem`);
* `sReadout d = √(F(·)(2 − F(·)))`, with the square root `exp(log w / 2)` on the slit plane
  (`sReadout_mem`), which agrees with the real `√(F(y)(2 − F(y)))` on `[0, 2]^d`
  (`sReadout_ofReal`).

It also records the contour identity in the form used for the linearity of the current
projection (`angF_eq_iterRect_readoutFn`).

## Deviations

* `Uread d` = (open box of half-width `η_d/4` around `[0, 2]` in each coordinate) `∩` (strip of
  analyticity of `F`) `∩` (preimage of the slit plane intersected with the disc of radius 4 under
  `F(2 − F)`); `Bread d = (16d)^d + 2`. Any open neighbourhood with these properties would do.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Wiring

open Complex Finset Set CriticalCounting.Nonlinear

/-! ### Definitions -/

/-- The open box `(−η/4, 2 + η/4) × (−η/4, η/4)` around `[0, 2]`, `η = η_d`. -/
def ubox (d : ℕ) : Set ℂ :=
  {ζ | -(etaD d / 4) < ζ.re ∧ ζ.re < 2 + etaD d / 4 ∧ |ζ.im| < etaD d / 4}

/-- The principal square root `exp(log w / 2)` (holomorphic on the slit plane). -/
def sqrtC (w : ℂ) : ℂ := Complex.exp (Complex.log w / 2)

/-- `F(z)(2 − F(z))`. -/
def sArg (d : ℕ) (z : Fin d → ℂ) : ℂ := angFc (lamC d) z * (2 - angFc (lamC d) z)

/-- The readout `√(F(z)(2 − F(z)))`. -/
def sReadout (d : ℕ) (z : Fin d → ℂ) : ℂ := sqrtC (sArg d z)

/-- The contour readout `R_i(x, z) = ∏_{i ≤ j < d} (x_j − z_j)^{−1}`. -/
def readoutFn (d : ℕ) (i : ℕ) (x z : Fin d → ℂ) : ℂ :=
  ∏ j ∈ Ico i d, (if h : j < d then x ⟨j, h⟩ - z ⟨j, h⟩ else 1)⁻¹

/-- The common open neighbourhood of `[0, 2]^d`. -/
def Uread (d : ℕ) : Set (Fin d → ℂ) :=
  (Set.univ.pi fun _ => ubox d) ∩
    (stripPi d (etaD d) ∩ sArg d ⁻¹' (slitPlane ∩ Metric.ball 0 4))

/-- The common bound. -/
def Bread (d : ℕ) : ℝ := (16 * (d : ℝ)) ^ d + 2

/-! ### Openness and the real box -/

lemma isOpen_ubox (d : ℕ) : IsOpen (ubox d) := by
  have h1 : IsOpen {ζ : ℂ | -(etaD d / 4) < ζ.re} := isOpen_lt continuous_const continuous_re
  have h2 : IsOpen {ζ : ℂ | ζ.re < 2 + etaD d / 4} := isOpen_lt continuous_re continuous_const
  have h3 : IsOpen {ζ : ℂ | |ζ.im| < etaD d / 4} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  exact h1.inter (h2.inter h3)

lemma continuousOn_sArg {d : ℕ} (hd : 2 ≤ d) : ContinuousOn (sArg d) (stripPi d (etaD d)) := by
  have h := (differentiableOn_angFc hd).continuousOn
  exact h.mul (continuousOn_const.sub h)

theorem isOpen_Uread {d : ℕ} (hd : 2 ≤ d) : IsOpen (Uread d) :=
  (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_ubox d).inter
    ((continuousOn_sArg hd).isOpen_inter_preimage (isOpen_stripPi d (etaD d))
      (isOpen_slitPlane.inter Metric.isOpen_ball))

lemma angF_pos {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) : 0 < angF (lamC d) y := by
  unfold angF
  exact Real.arsinh_pos_iff.mpr
    (mul_pos (Real.sqrt_pos.mpr (lamC_pos hd)) (prod_sech_pos y))

lemma sArg_ofReal {d : ℕ} (y : Fin d → ℝ) :
    sArg d (fun j => (y j : ℂ))
      = ((angF (lamC d) y * (2 - angF (lamC d) y) : ℝ) : ℂ) := by
  unfold sArg
  rw [angFc_ofReal]
  push_cast; ring

lemma sArgR_pos {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    0 < angF (lamC d) y * (2 - angF (lamC d) y) :=
  mul_pos (angF_pos hd y) (by linarith [(angF_mem_Ico hd y).2])

lemma sArgR_le_one {d : ℕ} (y : Fin d → ℝ) :
    angF (lamC d) y * (2 - angF (lamC d) y) ≤ 1 := by
  nlinarith [sq_nonneg (angF (lamC d) y - 1)]

/-- The real box lies in the neighbourhood. -/
theorem real_mem_Uread {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ)
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 2) : (fun j => (y j : ℂ)) ∈ Uread d := by
  have hη := etaD_pos hd
  refine ⟨fun j _ => ?_, fun j _ => ?_, ?_⟩
  · simp only [ubox, Set.mem_ofPred_eq, ofReal_re, ofReal_im, abs_zero]
    exact ⟨by linarith [(hy j).1], by linarith [(hy j).2], by linarith⟩
  · show |((y j : ℝ) : ℂ).im| < etaD d
    simp [hη]
  · show sArg d (fun j => (y j : ℂ)) ∈ slitPlane ∩ Metric.ball 0 4
    rw [sArg_ofReal]
    refine ⟨Complex.ofReal_mem_slitPlane.mpr (sArgR_pos hd y), ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sArgR_pos hd y)]
    linarith [sArgR_le_one y]

/-! ### The contour readouts -/

/-- Contour points stay at distance `≥ η/4` from the box. -/
lemma norm_sub_ge {d : ℕ} (hd : 2 ≤ d) {ζ : ℂ} (hζ : ζ ∈ rectBdry (corner0 d) (corner1 d))
    {w : ℂ} (hw : w ∈ ubox d) : etaD d / 4 ≤ ‖ζ - w‖ := by
  have hη := etaD_pos hd
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hwi := abs_lt.mp hw3
  rcases hζ with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> simp only [corner0, corner1] at h
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, h]
    exact le_abs.mpr (Or.inr (by linarith [hwi.2]))
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, h]
    exact le_abs.mpr (Or.inl (by linarith [hwi.2]))
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, h]
    exact le_abs.mpr (Or.inr (by linarith))
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, h]
    exact le_abs.mpr (Or.inl (by linarith))

lemma inv_quarter_eta {d : ℕ} (hd : 2 ≤ d) : (etaD d / 4)⁻¹ = 16 * d := by
  have : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                           linarith
  unfold etaD
  field_simp
  ring

lemma differentiableAt_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Finset ι} {g : ι → E → ℂ} {z : E} (h : ∀ j ∈ s, DifferentiableAt ℂ (g j) z) :
    DifferentiableAt ℂ (fun w => ∏ j ∈ s, g j w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-- `R_i(x, ·)` is a bounded analytic readout on the common neighbourhood. -/
theorem readoutFn_mem {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℂ}
    (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) (i : ℕ) :
    readoutFn d i x ∈ AnalyticReadout d (Uread d) (Bread d) := by
  have hη := etaD_pos hd
  have hne : ∀ z ∈ Uread d, ∀ j (h : j < d), x ⟨j, h⟩ - z ⟨j, h⟩ ≠ 0 := by
    intro z hz j h h0
    have := norm_sub_ge hd (hx ⟨j, h⟩ (mem_univ _)) (hz.1 ⟨j, h⟩ (mem_univ _))
    rw [h0, norm_zero] at this
    linarith
  refine ⟨?_, ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    unfold readoutFn
    apply differentiableAt_finset_prod
    intro j _
    by_cases hj : j < d
    · simp only [hj, dite_true]
      exact ((differentiableAt_const _).sub (differentiableAt_apply _ _)).inv (hne z hz j hj)
    · simp only [hj, dite_false, inv_one]
      exact differentiableAt_const _
  · intro z hz
    have h16 : (1 : ℝ) ≤ 16 * d := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    unfold readoutFn
    rw [norm_prod]
    calc ∏ j ∈ Finset.Ico i d, ‖(if h : j < d then x ⟨j, h⟩ - z ⟨j, h⟩ else 1)⁻¹‖
        ≤ ∏ _j ∈ Finset.Ico i d, (16 * (d : ℝ)) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
          by_cases hjd : j < d
          · simp only [hjd, dite_true, norm_inv]
            have hlow := norm_sub_ge hd (hx ⟨j, hjd⟩ (mem_univ _)) (hz.1 ⟨j, hjd⟩ (mem_univ _))
            rw [← inv_quarter_eta hd]
            exact inv_anti₀ (by linarith) hlow
          · simp only [hjd, dite_false, inv_one, norm_one]
            exact h16
      _ = (16 * (d : ℝ)) ^ (Finset.Ico i d).card := Finset.prod_const _
      _ ≤ (16 * (d : ℝ)) ^ d := by
          apply pow_le_pow_right₀ h16
          rw [Nat.card_Ico]; omega
      _ ≤ Bread d := by unfold Bread; linarith

/-- On the contour and real points the readout is `exactReadout`. -/
lemma exactReadout_eq_readoutFn {Ω : Type*} {d : ℕ} (c : Ω → Fin d → ℝ) (i : ℕ)
    (x : Fin d → ℂ) (ω : Ω) :
    exactReadout c i x ω = readoutFn d i x (fun j => (c ω j : ℂ)) := rfl

lemma readoutFn_zero_ofReal {d : ℕ} (x : Fin d → ℂ) (y : Fin d → ℝ) :
    readoutFn d 0 x (fun j => (y j : ℂ)) = ∏ j, (x j - (y j : ℂ))⁻¹ := by
  rw [← exactReadout_eq_readoutFn (fun _ : Unit => y) 0 x (), exactReadout_zero]
  rfl

lemma norm_readoutFn_le {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℂ}
    (hx : x ∈ bdryPi (corner0 d) (corner1 d) d) (i : ℕ) (y : Fin d → ℝ)
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 2) :
    ‖readoutFn d i x (fun j => (y j : ℂ))‖ ≤ (8 * (d : ℝ)) ^ d := by
  rw [← exactReadout_eq_readoutFn (fun _ : Unit => y) i x ()]
  exact norm_exactReadout_le hd _ (fun _ j => hy j) hx i ()

lemma continuousOn_readoutFn_zero {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ)
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 2) :
    ContinuousOn (fun x => readoutFn d 0 x (fun j => (y j : ℂ)))
      (bdryPi (corner0 d) (corner1 d) d) := by
  have e : (fun x => readoutFn d 0 x (fun j => (y j : ℂ))) = fun x => readout x y := by
    funext x; rw [readoutFn_zero_ofReal]; rfl
  rw [e]
  exact continuousOn_readout hd y hy

/-- The product Cauchy formula for `F`, with the readout `R_0`. -/
theorem angF_eq_iterRect_readoutFn {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ)
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 2) :
    ((2 * Real.pi * I) ^ d)⁻¹ * iterRect (corner0 d) (corner1 d) d
      (fun x => angFc (lamC d) x * readoutFn d 0 x (fun j => (y j : ℂ)))
      = (angF (lamC d) y : ℂ) := by
  simp_rw [readoutFn_zero_ofReal]
  exact angF_eq_iterRect hd y hy

/-! ### The square-root readout -/

lemma norm_sqrtC_le {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 4) : ‖sqrtC w‖ ≤ 2 := by
  unfold sqrtC
  rw [Complex.norm_exp, Complex.div_ofNat_re, Complex.log_re]
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hl : Real.log ‖w‖ ≤ Real.log 4 := Real.log_le_log hpos hw.le
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  calc Real.exp (Real.log ‖w‖ / 2) ≤ Real.exp (Real.log 2) := by
        apply Real.exp_le_exp.mpr; linarith
    _ = 2 := Real.exp_log (by norm_num)

lemma sqrtC_ofReal {a : ℝ} (ha : 0 < a) : sqrtC (a : ℂ) = (Real.sqrt a : ℂ) := by
  unfold sqrtC
  rw [← Complex.ofReal_log ha.le, show ((Real.log a : ℂ) / 2) = ((Real.log a / 2 : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha]
  ring_nf

/-- `√(F(2 − F))` is a bounded analytic readout on the common neighbourhood. -/
theorem sReadout_mem {d : ℕ} (hd : 2 ≤ d) : sReadout d ∈ AnalyticReadout d (Uread d) (Bread d) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have hs : z ∈ stripPi d (etaD d) := hz.2.1
    have hF : DifferentiableAt ℂ (angFc (lamC d) (k := d)) z :=
      (differentiableOn_angFc hd).differentiableAt ((isOpen_stripPi d (etaD d)).mem_nhds hs)
    have hA : DifferentiableAt ℂ (sArg d) z := hF.mul ((differentiableAt_const _).sub hF)
    have hslit : sArg d z ∈ slitPlane := hz.2.2.1
    have hL : DifferentiableAt ℂ (fun w => Complex.log (sArg d w) * (2 : ℂ)⁻¹) z :=
      (hA.clog hslit).mul_const _
    unfold sReadout sqrtC
    simp_rw [div_eq_mul_inv]
    exact hL.cexp
  · intro z hz
    have hslit : sArg d z ∈ slitPlane := hz.2.2.1
    have hball : sArg d z ∈ Metric.ball (0 : ℂ) 4 := hz.2.2.2
    rw [Metric.mem_ball, dist_zero_right] at hball
    have h2 := norm_sqrtC_le (slitPlane_ne_zero hslit) hball
    have : (0 : ℝ) ≤ (16 * (d : ℝ)) ^ d := by positivity
    unfold sReadout Bread
    linarith

/-- On `[0, 2]^d` the square-root readout is the real `√(F(y)(2 − F(y)))`. -/
theorem sReadout_ofReal {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    sReadout d (fun j => (y j : ℂ))
      = (Real.sqrt (angF (lamC d) y * (2 - angF (lamC d) y)) : ℂ) := by
  unfold sReadout
  rw [sArg_ofReal, sqrtC_ofReal (sArgR_pos hd y)]

end CriticalCounting.Wiring

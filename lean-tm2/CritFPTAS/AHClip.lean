import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# APPROXHYP FT-10 (node R9): clipping of scalar products by a Fourier integral

Design: `formalization/reports/APPROXHYP-design.md` §2.3 R9, §3 FT-10.

Source: `proof/readout.md:127–131`:

> For any scalar product `Y = ∏_j y_j` of local factors use a smooth `χ : ℝ → [0,1]` equal to one
> up to zero and to zero on `[1, ∞)`. Replace `Y` by `Y χ(log|Y| − b)`, using zero at a zero
> factor. This has gauge `C e^b` in the local alphabet of the factors. Indeed `f(x) = e^x χ(x)` and
> its second derivative are integrable, so `f` is an integral of unit phases with bounded total
> variation. Use the local contractions `(y_j/|y_j|) exp(iω log|y_j|)`, with zero at `y_j = 0`, and
> use the frequency multiplier `e^b e^{−iωb}` in Fourier inversion. … For `p' > p ≥ 1` the
> `p`-error is at most `e^{−b(p'−p)/p} ‖Y‖_{p'}^{p'/p}`.

* `clipChi x = smoothTransition (1 − x)`: smooth, in `[0,1]`, `1` on `(−∞, 0]`, `0` on `[1, ∞)`.
* `clip b Y = Y χ(log|Y| − b)` (`0` at `Y = 0`).
* `unitPhase ω y = (y/|y|) e^{2πiω log|y|}` (`0` at `y = 0`): a contraction of the local factor
  (the source's frequency `ω` is `2π ω` here, matching Mathlib's Fourier convention).

`clip_fourier`: `clip b (∏ y_j) = ∫ ψ(ω) e^{b − 2πiωb} ∏_j unitPhase ω y_j dω` with an integrable
`ψ` (the Fourier transform of the Schwartz function `e^x χ(x)`) not depending on `b`, the number
of factors or the factors; hence the clipped product is a mixture of products of unit phases with
total variation `e^b ∫|ψ|` (the gauge `C e^b`).

Main statements (frozen): `clipChi_spec`, `norm_unitPhase_le`, `clip_fourier`, `clip_bounds`,
`clip_Lp_error`.
-/

namespace CritFPTAS.AH

open MeasureTheory

/-- The cutoff `χ(x) = smoothTransition (1 − x)`: `1` for `x ≤ 0`, `0` for `x ≥ 1`. -/
noncomputable def clipChi (x : ℝ) : ℝ := Real.smoothTransition (1 - x)

/-- The clipped product `Y χ(log|Y| − b)`, with `0` at `Y = 0` (`proof/readout.md:127`). -/
noncomputable def clip (b : ℝ) (Y : ℂ) : ℂ :=
  if Y = 0 then 0 else Y * (clipChi (Real.log ‖Y‖ - b) : ℂ)

/-- The local unit-phase contraction `(y/|y|) e^{2πiω log|y|}`, `0` at `y = 0`
(`proof/readout.md:128–130`). -/
noncomputable def unitPhase (ω : ℝ) (y : ℂ) : ℂ :=
  if y = 0 then 0
  else (y / (‖y‖ : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * ω * Real.log ‖y‖)

/-- **The cutoff** (`proof/readout.md:127`): `χ` is smooth (`C^∞`; note `(⊤ : ℕ∞)` cast to
`WithTop ℕ∞` is `∞`, not the analytic class `ω`) with values in `[0,1]`, equal to one on
`(−∞, 0]` and to zero on `[1, ∞)`. -/
theorem clipChi_spec :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) clipChi ∧ (∀ x, 0 ≤ clipChi x ∧ clipChi x ≤ 1) ∧
      (∀ x ≤ 0, clipChi x = 1) ∧ ∀ x, 1 ≤ x → clipChi x = 0 := by
  refine ⟨?_, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx => Real.smoothTransition.one_of_one_le (by linarith),
    fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The unit phases are contractions (`proof/readout.md:128–130`). -/
theorem norm_unitPhase_le (ω : ℝ) (y : ℂ) : ‖unitPhase ω y‖ ≤ 1 := by
  unfold unitPhase
  split_ifs with hy
  · simp
  · have hn : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hy).ne'
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_pos_iff.2 hy).ne', Complex.norm_exp]
    simp

/-- The real profile `g(x) = e^x χ(x)`. -/
noncomputable def clipG (x : ℝ) : ℝ := Real.exp x * clipChi x

theorem clipG_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) clipG :=
  Real.contDiff_exp.mul clipChi_spec.1

/-- Derivative bounds for `g`: on `x < 0` all derivatives equal `e^x`; on `x > 1` they vanish. -/
theorem norm_iteratedFDeriv_clipG_of_neg (n : ℕ) {x : ℝ} (hx : x < 0) :
    ‖iteratedFDeriv ℝ n clipG x‖ = Real.exp x := by
  have hev : clipG =ᶠ[nhds x] Real.exp := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp only [clipG, clipChi_spec.2.2.1 y (le_of_lt hy), mul_one]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hev.iteratedDeriv_eq n, iteratedDeriv_eq_iterate,
    Real.iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]

theorem iteratedFDeriv_clipG_of_gt (n : ℕ) {x : ℝ} (hx : 1 < x) :
    ‖iteratedFDeriv ℝ n clipG x‖ = 0 := by
  have hev : clipG =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [clipG, clipChi_spec.2.2.2 y (le_of_lt hy), mul_zero]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hev.iteratedDeriv_eq n]
  simp

theorem clipG_decay (k n : ℕ) : ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n clipG x‖ ≤ C := by
  have hcont : Continuous fun x => iteratedFDeriv ℝ n clipG x :=
    clipG_contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max (k.factorial : ℝ) M, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · rw [norm_iteratedFDeriv_clipG_of_neg n hx]
    have h1 := Real.pow_div_factorial_le_exp (-x) (by linarith) k
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hf] at h1
    have h2 : ‖x‖ ^ k = (-x) ^ k := by rw [Real.norm_eq_abs, abs_of_neg hx]
    rw [h2]
    have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    calc (-x) ^ k * Real.exp x ≤ Real.exp (-x) * k.factorial * Real.exp x :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      _ = k.factorial := by rw [mul_comm (Real.exp (-x)), mul_assoc, h3, mul_one]
      _ ≤ _ := le_max_left _ _
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hxk : ‖x‖ ^ k ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg hx]; exact pow_le_one₀ hx hx1
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n clipG x‖ ≤ 1 * ‖iteratedFDeriv ℝ n clipG x‖ :=
            mul_le_mul_of_nonneg_right hxk (norm_nonneg _)
        _ ≤ M := by rw [one_mul]; exact hM x ⟨hx, hx1⟩
        _ ≤ _ := le_max_right _ _
    · rw [iteratedFDeriv_clipG_of_gt n hx1, mul_zero]
      exact le_trans (by positivity) (le_max_left _ _)

/-- The complex profile `f(x) = e^x χ(x)` as a Schwartz function. -/
noncomputable def clipS : SchwartzMap ℝ ℂ where
  toFun := fun x => ((clipG x : ℝ) : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp clipG_contDiff
  decay' := by
    intro k n
    obtain ⟨C, hC⟩ := clipG_decay k n
    refine ⟨C, fun x => ?_⟩
    have e : ‖iteratedFDeriv ℝ n (fun x => ((clipG x : ℝ) : ℂ)) x‖ =
        ‖iteratedFDeriv ℝ n clipG x‖ := by
      have := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (clipG_contDiff.contDiffAt (x := x))
        (i := n) (by exact_mod_cast le_top)
      exact this
    rw [e]; exact hC x

theorem clipS_apply (x : ℝ) : clipS x = ((clipG x : ℝ) : ℂ) := rfl

/-- **Fourier representation of the clipping** (`proof/readout.md:127–131`; design §2.3 R9,
§3 FT-10): there is an integrable `ψ` (independent of `b`, of the number of factors and of the
factors) with `clip b (∏_j y_j) = ∫ ψ(ω) e^{b − 2πiωb} ∏_j unitPhase ω (y_j) dω`. -/
theorem clip_fourier :
    ∃ (ψ : ℝ → ℂ) (Cclip : ℝ), Integrable ψ ∧ ((∫ ω, ‖ψ ω‖) ≤ Cclip) ∧
      ∀ (b : ℝ) (m : ℕ) (y : Fin m → ℂ),
        clip b (∏ j, y j) = ∫ ω, ψ ω * Complex.exp ((b : ℂ) - 2 * Real.pi * Complex.I * ω * b) *
          ∏ j, unitPhase ω (y j) := by
  set ψ : ℝ → ℂ := FourierTransform.fourier (clipS : ℝ → ℂ) with hψ
  have hψint : Integrable ψ := by
    rw [hψ, ← SchwartzMap.fourier_coe]; exact (FourierTransform.fourier clipS).integrable
  have hinv : FourierTransformInv.fourierInv ψ = (clipS : ℝ → ℂ) :=
    clipS.continuous.fourierInv_fourier_eq clipS.integrable hψint
  refine ⟨ψ, ∫ ω, ‖ψ ω‖, hψint, le_rfl, ?_⟩
  intro b m y
  by_cases hY : ∏ j, y j = 0
  · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hY
    have h0 : ∀ ω : ℝ, ∏ j, unitPhase ω (y j) = 0 := fun ω =>
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [unitPhase, hj])
    simp [hY, clip, h0]
  · have hyj : ∀ j, y j ≠ 0 := fun j h => hY (Finset.prod_eq_zero (Finset.mem_univ j) h)
    set Y := ∏ j, y j with hYdef
    set L := Real.log ‖Y‖ with hL
    have hYn : 0 < ‖Y‖ := norm_pos_iff.2 hY
    have hprod : ∀ ω : ℝ, ∏ j, unitPhase ω (y j) =
        Y / (‖Y‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω * L) := by
      intro ω
      simp only [unitPhase, if_neg (hyj _)]
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← Complex.exp_sum]
      congr 1
      · rw [hYdef, norm_prod]; push_cast; rfl
      · congr 1
        rw [← Finset.mul_sum, hL, hYdef, norm_prod,
          Real.log_prod (fun j _ => norm_ne_zero_iff.2 (hyj j))]
        push_cast; rfl
    have hpt := congr_fun hinv (L - b)
    rw [Real.fourierInv_eq'] at hpt
    have hclip : clip b Y = Y / (‖Y‖ : ℂ) * Complex.exp b * clipS (L - b) := by
      have hE : Real.exp b * Real.exp (L - b) = ‖Y‖ := by
        rw [← Real.exp_add, show b + (L - b) = L by ring, hL, Real.exp_log hYn]
      have hYc : (‖Y‖ : ℂ) ≠ 0 := by exact_mod_cast hYn.ne'
      rw [clipS_apply, clipG]
      simp only [clip, if_neg hY]
      change Y * (clipChi (L - b) : ℂ) = _
      have h2 : Complex.exp (b : ℂ) * (((Real.exp (L - b) * clipChi (L - b) : ℝ)) : ℂ) =
          (‖Y‖ : ℂ) * (clipChi (L - b) : ℂ) := by
        rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← mul_assoc, hE, Complex.ofReal_mul]
      rw [mul_assoc (Y / _), h2]
      field_simp
    rw [hclip, ← hpt, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have hin : inner ℝ ω (L - b) = (L - b) * ω := by simp
    simp only [hprod, smul_eq_mul, hin]
    have hexp : Complex.exp (b : ℂ) * Complex.exp (((2 * Real.pi * ((L - b) * ω) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((b : ℂ) - 2 * Real.pi * Complex.I * ω * b) *
          Complex.exp (2 * Real.pi * Complex.I * ω * L) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Y / (‖Y‖ : ℂ) * Complex.exp (b : ℂ) *
          (Complex.exp (((2 * Real.pi * ((L - b) * ω) : ℝ) : ℂ) * Complex.I) * ψ ω)
        = Y / (‖Y‖ : ℂ) * (Complex.exp (b : ℂ) *
            Complex.exp (((2 * Real.pi * ((L - b) * ω) : ℝ) : ℂ) * Complex.I)) * ψ ω := by ring
      _ = _ := by rw [hexp]; ring_nf

/-- **Pointwise clipping bounds** (`proof/readout.md:127, 131`): `|clip_b Y| ≤ |Y|`, and
`clip_b Y = Y` when `|Y| ≤ e^b`. -/
theorem clip_bounds (b : ℝ) (Y : ℂ) :
    ‖clip b Y‖ ≤ ‖Y‖ ∧ ‖clip b Y - Y‖ ≤ if ‖Y‖ ≤ Real.exp b then 0 else ‖Y‖ := by
  have hχ := clipChi_spec
  unfold clip
  by_cases hY : Y = 0
  · subst hY; simp
  · rw [if_neg hY]
    have h0 := (hχ.2.1 (Real.log ‖Y‖ - b)).1
    have h1 := (hχ.2.1 (Real.log ‖Y‖ - b)).2
    refine ⟨?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_of_le_one_right (norm_nonneg _) h1
    · split_ifs with hb
      · have : Real.log ‖Y‖ - b ≤ 0 := by
          have := Real.log_le_log (norm_pos_iff.2 hY) hb
          rw [Real.log_exp] at this; linarith
        rw [hχ.2.2.1 _ this]; simp
      · rw [show Y * (clipChi (Real.log ‖Y‖ - b) : ℂ) - Y =
            Y * ((clipChi (Real.log ‖Y‖ - b) - 1 : ℝ) : ℂ) by push_cast; ring]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        nlinarith [norm_nonneg Y]

/-- **The `L^p` clipping error** (`proof/readout.md:131`): for `p' > p ≥ 1`,
`‖clip_b Y − Y‖_p ≤ e^{−b(p'−p)/p} ‖Y‖_{p'}^{p'/p}`. -/
theorem clip_Lp_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {p p' : ℝ} (hp : 1 ≤ p) (hpp' : p < p') (Y : Ω → ℂ) (hY : MemLp Y (ENNReal.ofReal p') μ)
    (b : ℝ) :
    eLpNorm (fun ω => clip b (Y ω) - Y ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (Real.exp (-b * (p' - p) / p)) *
        eLpNorm Y (ENNReal.ofReal p') μ ^ (p' / p) := by
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p' := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hp'ne : ENNReal.ofReal p' ≠ 0 := by simp [hp'0]
  have hclip : Measurable (clip b) := by
    have hlog : Measurable (fun z : ℂ => Real.log ‖z‖ - b) :=
      (measurable_norm.log).sub measurable_const
    have hχ := clipChi_spec.1.continuous.measurable.comp hlog
    have he : clip b = fun z : ℂ => z * (clipChi (Real.log ‖z‖ - b) : ℂ) := by
      funext z
      by_cases h : z = 0 <;> simp [clip, h]
    rw [he]
    exact measurable_id.mul (Complex.continuous_ofReal.measurable.comp hχ)
  have hYm := hY.aestronglyMeasurable
  have herr : AEStronglyMeasurable (fun ω => clip b (Y ω) - Y ω) μ :=
    (hclip.comp_aemeasurable hYm.aemeasurable).aestronglyMeasurable.sub hYm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top herr,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'ne ENNReal.ofReal_ne_top hYm,
    ENNReal.toReal_ofReal hp0.le,
    ENNReal.toReal_ofReal hp'0.le]
  have hpt : ∀ ω, ‖clip b (Y ω) - Y ω‖ₑ ^ p ≤
      ENNReal.ofReal (Real.exp (-b * (p' - p))) * ‖Y ω‖ₑ ^ p' := by
    intro ω
    rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'0.le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨-, hb2⟩ := clip_bounds b (Y ω)
    split_ifs at hb2 with hle
    · have : ‖clip b (Y ω) - Y ω‖ = 0 := le_antisymm hb2 (norm_nonneg _)
      rw [this, Real.zero_rpow hp0.ne']
      positivity
    · have hle := not_le.1 hle
      have hypos : 0 < ‖Y ω‖ := (Real.exp_pos b).trans hle
      have hd : 0 ≤ p' - p := by linarith
      calc ‖clip b (Y ω) - Y ω‖ ^ p ≤ ‖Y ω‖ ^ p := Real.rpow_le_rpow (norm_nonneg _) hb2 hp0.le
        _ = Real.exp (-b * (p' - p)) * Real.exp b ^ (p' - p) * ‖Y ω‖ ^ p := by
            rw [← Real.exp_mul, ← Real.exp_add]
            simp
        _ ≤ Real.exp (-b * (p' - p)) * ‖Y ω‖ ^ (p' - p) * ‖Y ω‖ ^ p := by
            gcongr
        _ = Real.exp (-b * (p' - p)) * ‖Y ω‖ ^ p' := by
            rw [mul_assoc, ← Real.rpow_add hypos, sub_add_cancel]
  calc (∫⁻ ω, ‖clip b (Y ω) - Y ω‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal (Real.exp (-b * (p' - p))) * ∫⁻ ω, ‖Y ω‖ₑ ^ p' ∂μ) ^ (1 / p) := by
        apply ENNReal.rpow_le_rpow _ (by positivity)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (-b * (p' - p) / p)) *
          ((∫⁻ ω, ‖Y ω‖ₑ ^ p' ∂μ) ^ (1 / p')) ^ (p' / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
          ← ENNReal.rpow_mul]
        congr 2
        · ring
        · field_simp

end CritFPTAS.AH

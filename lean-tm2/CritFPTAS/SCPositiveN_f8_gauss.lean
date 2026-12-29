import CritFPTAS.SCPositiveSplit
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# SC-POSITIVE node `[F8-GAUSS]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node table, hints) and §16 (result).
Proves `f8_gauss_proof : PosF8GaussStmt` (frozen statement `SCPositiveSplit.lean:241`,
sha256 `0c0e53a5…` of `SCPositiveSplit.lean`; `gaussMom` in `SCPositiveDefs.lean`, `26f180ed…`).
No `may_assume`. Source (positive.md §4): "Tilt the Gaussian on the tuple by the linear functional
with coefficients `u`. Its entropy relative to the original is `k/2` and its means are `1/u_a` …
For a standard normal `Z_0`, `inf_{0≤h≤1} E log|1+hZ_0| > −∞` by the uniform density bound on
`[−1/2,1/2]` when `h>0`. Jensen after the change of measure therefore gives
`log EΠ_a g_{i_a}² ≥ −Ck−2Σ_a log u_a`".

## Proof (the source route)

Put `s = Σ_a u_a e_{I a}`, `m_a = 1/u_a`. The barrier equations give `(Js)_{I a} = m_a` and
`s^⊤Js = k`.

1. **Cameron–Martin** (`lintegral_mvg_shift`): for measurable `g ≥ 0`,
   `E g(x) = E[e^{−⟨s,x⟩−s^⊤Js/2} g(x + Js)]` under `N(0,J)`. Proof: `N(0,J)` is the image of the
   product `γ = ⊗ N(0,1)` under `z ↦ √J z` (`multivariateGaussian`, `map_pi_eq_stdGaussian`); on `γ`
   the tilt by `exp(−⟨w,z⟩−|w|²/2)` is the product of the 1-D tilts, each `N(−w_i,1)`
   (`gaussianPDFReal` identity), so it maps to `γ` under `z ↦ z + w` (`Measure.pi_eq` with the
   product formula from independence of coordinates, `Measure.pi_map_pi`,
   `gaussianReal_map_add_const`); take `w = √J s`, using `√J` symmetric and `√J√J = J`.
2. **Jensen** (`jensen_exp`): `∫⁻ e^φ ≥ e^{∫φ}` for integrable `φ` (from `e^t ≥ 1+t`; no
   integrability of `e^φ` needed). With `φ = Σ_a 2 log(x_{I a}+m_a) − Σ_a u_a x_{I a} − k/2`, which
   equals the log of the shifted integrand off the null set `{∃a, x_{I a} + m_a = 0}`.
3. **1-D bound** (`log_gauss`): `E log|Y| ≥ log m − cLog` for `Y ∼ N(m,v)`, every `v ≥ 0`, with
   `cLog = log 2 + ∫⁻ (−log|t|)⁺ dt` (finite by `intervalIntegrable_log'`): on `{Y < m/2}` the
   density is `≤ 2/m` (the source's "uniform density bound"), and `y = (m/2)t` rescales. The source's
   restriction `h ≤ 1` (`A_aa u_a² ≤ 1`, from `J ≥ 0` entrywise) is not needed: the bound holds for
   all variances, so the hypothesis `∀ i j, 0 ≤ J i j` is unused.
4. The marginals `x_{I a} ∼ N(0, J_{I a I a})` (`measurePreserving_eval_multivariateGaussian`)
   give `E x_{I a} = 0` and the log moments; integrability of `Π_a x_{I a}²` from Fernique
   (`IsGaussian.memLp_id`) and `|x_i| ≤ ‖x‖`. Constant `C = 2·cLog + 1/2`.

Reused (Mathlib): `multivariateGaussian`, `map_pi_eq_stdGaussian`, `toEuclideanCLM_toLp`,
`CFC.sqrt_mul_sqrt_self`, `CFC.sqrt_nonneg`, `measurePreserving_eval_multivariateGaussian`,
`IsGaussian.memLp_id`, `IsGaussian.integrable_id`, `MemLp.integrable_norm_pow`, `PiLp.norm_apply_le`,
`gaussianReal_of_var_ne_zero`, `gaussianPDFReal`, `gaussianReal_map_add_const`,
`nullSingletonClass_gaussianReal`, `integral_id_gaussianReal`, `Measure.pi_eq`, `Measure.pi_map_pi`,
`iIndepFun_pi`, `lintegral_prod_eq_prod_lintegral_of_indepFun`, `measurePreserving_eval`,
`withDensity_mul`, `lintegral_withDensity_eq_lintegral_mul`, `Real.map_volume_mul_left`,
`intervalIntegral.intervalIntegrable_log'`, `intervalIntegrable_iff_integrableOn_Icc_of_le`,
`ofReal_integral_eq_lintegral_ofReal`, `hasFiniteIntegral_iff_ofReal`, `Real.add_one_le_exp`.
New (none in Mathlib at the pin): finite-dimensional Cameron–Martin, the `pi`/`withDensity`
product identity for the tilt, the 1-D log-moment bound, Jensen for `exp` in `lintegral` form.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal NNReal MatrixOrder

namespace CritFPTAS.SCPositive
namespace F8Gauss

/-! ### 1. One-dimensional Cameron–Martin -/

/-- The 1-D tilt density `exp(-w z - w²/2)`. -/
def tiltD (w z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(w * z) - w ^ 2 / 2))

lemma measurable_tiltD (w : ℝ) : Measurable (tiltD w) := by unfold tiltD; fun_prop

lemma gaussianPDFReal_mul_exp (w z : ℝ) :
    gaussianPDFReal 0 1 z * Real.exp (-(w * z) - w ^ 2 / 2) = gaussianPDFReal (-w) 1 z := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, sub_neg_eq_add]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma gaussianReal_withDensity_tiltD (w : ℝ) :
    (gaussianReal 0 1).withDensity (tiltD w) = gaussianReal (-w) 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_tiltD w)]
  congr 1
  funext z
  simp only [Pi.mul_apply, gaussianPDF, tiltD]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_mul_exp]

/-! ### 2. The product version -/

section pi

variable {ι : Type*} [Fintype ι]

/-- The standard Gaussian product measure on `ι → ℝ`. -/
abbrev gam (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1

/-- The product tilt density. -/
def tiltPi (w : ι → ℝ) (z : ι → ℝ) : ℝ≥0∞ := ∏ i, tiltD (w i) (z i)

lemma measurable_tiltPi (w : ι → ℝ) : Measurable (tiltPi w) := by
  unfold tiltPi
  exact Finset.measurable_prod _ fun i _ => (measurable_tiltD (w i)).comp (measurable_pi_apply i)

lemma indicator_univ_pi_prod (s : ι → Set ℝ) (f : ι → ℝ → ℝ≥0∞) (z : ι → ℝ) :
    (Set.univ.pi s).indicator (fun z => ∏ i, f i (z i)) z = ∏ i, (s i).indicator (f i) (z i) := by
  by_cases hz : z ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hz]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
  · rw [Set.indicator_of_notMem hz]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
    obtain ⟨i, hi⟩ := hz
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

lemma gam_withDensity_tiltPi (w : ι → ℝ) :
    (gam ι).withDensity (tiltPi w) = Measure.pi fun i => gaussianReal (-w i) 1 := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : (Set.univ.pi s).indicator (tiltPi w) =
      fun z => ∏ i, (s i).indicator (tiltD (w i)) (z i) := by
    funext z; exact indicator_univ_pi_prod s (fun i => tiltD (w i)) z
  rw [h1]
  have hm : ∀ i, Measurable ((s i).indicator (tiltD (w i))) :=
    fun i => (measurable_tiltD _).indicator (hs i)
  have hind := iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1)
    (X := fun i => (s i).indicator (tiltD (w i))) (fun i => (hm i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i => (hm i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← gaussianReal_withDensity_tiltD, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).lintegral_comp (hm i)

lemma gam_map_add (w : ι → ℝ) :
    ((gam ι).withDensity (tiltPi w)).map (· + w) = gam ι := by
  rw [gam_withDensity_tiltPi]
  have : (fun z : ι → ℝ => z + w) = fun z i => (fun t => t + w i) (z i) := by funext z i; rfl
  rw [this, Measure.pi_map_pi (hμ := fun i => by rw [gaussianReal_map_add_const]; infer_instance)
    (fun i => (measurable_add_const _).aemeasurable)]
  congr 1; funext i
  rw [gaussianReal_map_add_const]; simp

/-- **Finite-dimensional Cameron–Martin** for the standard Gaussian product measure. -/
lemma lintegral_gam_shift (w : ι → ℝ) (g : (ι → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂(gam ι) = ∫⁻ z, tiltPi w z * g (z + w) ∂(gam ι) := by
  conv_lhs => rw [← gam_map_add w]
  rw [lintegral_map hg (measurable_add_const w),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_tiltPi w)
      (g := fun z => g (z + w)) (hg.comp (measurable_add_const w))]
  rfl

lemma tiltPi_eq (w z : ι → ℝ) :
    tiltPi w z = ENNReal.ofReal (Real.exp (-(w ⬝ᵥ z) - (w ⬝ᵥ w) / 2)) := by
  unfold tiltPi tiltD
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  simp only [dotProduct, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end pi

/-! ### 3. The multivariate Gaussian -/

section mvg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma multivariateGaussian_eq_map (J : Matrix ι ι ℝ) :
    multivariateGaussian 0 J = (gam ι).map (fun z => toLp 2 (CFC.sqrt J *ᵥ z)) := by
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply, zero_add, toEuclideanCLM_toLp]

lemma sqrt_transpose (J : Matrix ι ι ℝ) : (CFC.sqrt J)ᵀ = CFC.sqrt J := by
  have h := (CFC.sqrt_nonneg J).isSelfAdjoint
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- **Cameron–Martin for `N(0, J)`**: tilting by `s` shifts by `J s`. -/
lemma lintegral_mvg_shift (J : Matrix ι ι ℝ) (hJ : J.PosSemidef) (s : ι → ℝ)
    (g : EuclideanSpace ℝ ι → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂(multivariateGaussian 0 J) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(s ⬝ᵥ x.ofLp) - (s ⬝ᵥ J *ᵥ s) / 2)) *
        g (x + toLp 2 (J *ᵥ s)) ∂(multivariateGaussian 0 J) := by
  set R := CFC.sqrt J with hR
  have hRR : R * R = J := CFC.sqrt_mul_sqrt_self J hJ.nonneg
  have hRt : Rᵀ = R := sqrt_transpose J
  have hmeasT : Measurable (fun z : ι → ℝ => toLp 2 (R *ᵥ z)) := by fun_prop
  rw [multivariateGaussian_eq_map, lintegral_map hg hmeasT, lintegral_map (by fun_prop) hmeasT,
    lintegral_gam_shift (R *ᵥ s) (fun z => g (toLp 2 (R *ᵥ z))) (hg.comp hmeasT)]
  refine lintegral_congr fun z => ?_
  congr 1
  · rw [tiltPi_eq]
    congr 4
    · rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hRt, dotProduct_comm]
    · rw [dotProduct_mulVec, ← mulVec_transpose, hRt, mulVec_mulVec, hRR, dotProduct_comm]
  · congr 1
    rw [mulVec_add, mulVec_mulVec, hRR]
    rfl

/-! ### 4. Integrability of the moment -/

lemma integrable_prod_sq (J : Matrix ι ι ℝ) {k : ℕ} (I : Fin k → ι) :
    Integrable (fun x : EuclideanSpace ℝ ι => ∏ a, x.ofLp (I a) ^ 2)
      (multivariateGaussian 0 J) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  · have hmem := IsGaussian.memLp_id (multivariateGaussian 0 J) ((2 * k : ℕ) : ℝ≥0∞)
      (ENNReal.natCast_ne_top _)
    have hint := hmem.integrable_norm_pow (by omega)
    refine hint.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun a _ => sq_nonneg _)]
    calc ∏ a, x.ofLp (I a) ^ 2 ≤ ∏ _a : Fin k, ‖x‖ ^ 2 :=
          Finset.prod_le_prod₀ (fun a _ => sq_nonneg _) (fun a _ => by
            have h := PiLp.norm_apply_le x (I a)
            rw [Real.norm_eq_abs] at h
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h 2)
      _ = ‖id x‖ ^ (2 * k) := by simp [Finset.prod_const, pow_mul]

/-! ### 4b. Marginals -/

lemma mp_eval (J : Matrix ι ι ℝ) (hJ : J.PosSemidef) (i : ι) :
    MeasurePreserving (fun x : EuclideanSpace ℝ ι => x.ofLp i) (multivariateGaussian 0 J)
      (gaussianReal 0 (J i i).toNNReal) := by
  simpa using measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hJ (i := i)

lemma mp_marg (J : Matrix ι ι ℝ) (hJ : J.PosSemidef) (i : ι) (c : ℝ) :
    MeasurePreserving (fun x : EuclideanSpace ℝ ι => x.ofLp i + c) (multivariateGaussian 0 J)
      (gaussianReal c (J i i).toNNReal) := by
  have h2 : MeasurePreserving (fun y : ℝ => y + c) (gaussianReal 0 (J i i).toNNReal)
      (gaussianReal c (J i i).toNNReal) :=
    ⟨measurable_add_const c, by rw [gaussianReal_map_add_const, zero_add]⟩
  exact h2.comp (mp_eval J hJ i)

end mvg

/-! ### 5. The one-dimensional logarithmic bound -/

/-- `∫⁻ ofReal(-log t) dt` (finite: the integrand vanishes off `[-1,1]`). -/
def logNegInt : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (-Real.log t)

lemma logNegInt_lt_top : logNegInt < ∞ := by
  have h1 : (fun t => ENNReal.ofReal (-Real.log t)) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun t => ENNReal.ofReal (-Real.log t)) := by
    funext t
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, ENNReal.ofReal_eq_zero, neg_nonpos, ← Real.log_abs]
      apply Real.log_nonneg
      rw [Set.mem_Icc, ← abs_le] at ht
      exact (not_le.1 ht).le
  unfold logNegInt
  rw [h1, lintegral_indicator measurableSet_Icc]
  have hi : IntegrableOn Real.log (Set.Icc (-1 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1
      intervalIntegral.intervalIntegrable_log'
  exact hi.neg.lintegral_lt_top

lemma pdf_le (m : ℝ) (hm : 0 < m) (v : ℝ≥0) (hv : v ≠ 0) (y : ℝ) (hy : y ≤ m / 2) :
    gaussianPDFReal m v y ≤ 2 / m := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  set P := gaussianPDFReal m v y with hP
  have hP0 : 0 ≤ P := gaussianPDFReal_nonneg _ _ _
  have key : (m / 2 * P) ^ 2 ≤ 1 := by
    have he : Real.exp (-(y - m) ^ 2 / (2 * v)) ^ 2 = Real.exp (-(y - m) ^ 2 / v) := by
      rw [sq, ← Real.exp_add]; congr 1; field_simp; ring
    have hsq : P ^ 2 = (2 * Real.pi * v)⁻¹ * Real.exp (-(y - m) ^ 2 / v) := by
      rw [hP, gaussianPDFReal, mul_pow, inv_pow, Real.sq_sqrt (by positivity), he]
    set t := (m / 2) ^ 2 / v with ht
    have ht0 : 0 ≤ t := by positivity
    have hexp : Real.exp (-(y - m) ^ 2 / v) ≤ Real.exp (-t) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_le_neg_iff, ht]
      apply div_le_div_of_nonneg_right _ hv'.le
      nlinarith
    have htexp : t * Real.exp (-t) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp t]
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.two_le_pi]
    calc (m / 2 * P) ^ 2 = (m / 2) ^ 2 * P ^ 2 := by ring
      _ = (2 * Real.pi)⁻¹ * (t * Real.exp (-(y - m) ^ 2 / v)) := by
          rw [hsq, ht]; field_simp
      _ ≤ (2 * Real.pi)⁻¹ * (t * Real.exp (-t)) := by gcongr
      _ ≤ (2 * Real.pi)⁻¹ * 1 := by gcongr
      _ ≤ 1 := by rw [mul_one]; exact inv_le_one_of_one_le₀ hpi
  have h2 : m / 2 * P ≤ 1 := by
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ m / 2) hP0]
  rw [le_div_iff₀ hm]; linarith

lemma ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- The absolute constant of the 1-D bound. -/
def cLog : ℝ := Real.log 2 + logNegInt.toReal

lemma cLog_nonneg : 0 ≤ cLog := add_nonneg (Real.log_nonneg (by norm_num)) ENNReal.toReal_nonneg

/-- **The 1-D bound** `E log|Y| ≥ log m − cLog` for `Y ∼ N(m, v)`, `m > 0`, any `v`. -/
lemma log_gauss (m : ℝ) (hm : 0 < m) (v : ℝ≥0) :
    (∀ᵐ y ∂(gaussianReal m v), y ≠ 0) ∧ Integrable Real.log (gaussianReal m v) ∧
      Real.log m - cLog ≤ ∫ y, Real.log y ∂(gaussianReal m v) := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var]
    refine ⟨?_, integrable_dirac (by simp), ?_⟩
    · rw [ae_dirac_eq]; exact hm.ne'
    · rw [integral_dirac]; linarith [cLog_nonneg]
  set ν := gaussianReal m v with hν
  have := nullSingletonClass_gaussianReal (μ := m) hv
  have hae : ∀ᵐ y ∂ν, y ≠ 0 := by
    rw [ae_iff]
    have : {a : ℝ | ¬ a ≠ 0} = {0} := by ext; simp
    rw [this]; exact measure_singleton 0
  set n : ℝ → ℝ := fun y => max (Real.log (m / 2) - Real.log y) 0 with hn
  have hn0 : ∀ y, 0 ≤ n y := fun y => le_max_right _ _
  have hnm : Measurable n := by
    simp only [hn]; exact (measurable_const.sub Real.measurable_log).max measurable_const
  have hm2 : 0 < m / 2 := by positivity
  -- the substitution `y = (m/2) t`
  have hsub : ∫⁻ y, ENNReal.ofReal (n y) = ENNReal.ofReal (m / 2) * logNegInt := by
    have hmap := Real.map_volume_mul_left hm2.ne'
    have h1 : ∫⁻ t, ENNReal.ofReal (n (m / 2 * t)) =
        ENNReal.ofReal |(m / 2)⁻¹| * ∫⁻ y, ENNReal.ofReal (n y) := by
      rw [← lintegral_map hnm.ennreal_ofReal (measurable_const_mul _), hmap,
        lintegral_smul_measure]
      rfl
    have h2 : ∫⁻ t, ENNReal.ofReal (n (m / 2 * t)) = logNegInt := by
      unfold logNegInt
      apply lintegral_congr_ae
      have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
        rw [ae_iff]
        have : {a : ℝ | ¬ a ≠ 0} = {0} := by ext; simp
        rw [this]; exact measure_singleton 0
      filter_upwards [h0] with t ht
      simp only [hn]
      rw [Real.log_mul hm2.ne' ht, ofReal_max_zero]
      congr 1; ring
    rw [h2, abs_of_pos (inv_pos.2 hm2)] at h1
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul hm2.le, mul_inv_cancel₀ hm2.ne',
      ENNReal.ofReal_one, one_mul]
  have hlint : ∫⁻ y, ENNReal.ofReal (n y) ∂ν ≤ logNegInt := by
    rw [hν, gaussianReal_of_var_ne_zero _ hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hnm.ennreal_ofReal]
    calc ∫⁻ y, (gaussianPDF m v * fun y => ENNReal.ofReal (n y)) y
        ≤ ∫⁻ y, ENNReal.ofReal (2 / m) * ENNReal.ofReal (n y) := by
          apply lintegral_mono; intro y
          simp only [Pi.mul_apply, gaussianPDF]
          by_cases hy : n y = 0
          · simp [hy]
          · gcongr
            apply pdf_le m hm v hv y
            by_contra hlt
            push Not at hlt
            apply hy
            simp only [hn]
            apply max_eq_right
            have := Real.log_lt_log hm2 hlt
            linarith
      _ = ENNReal.ofReal (2 / m) * ∫⁻ y, ENNReal.ofReal (n y) :=
          lintegral_const_mul _ hnm.ennreal_ofReal
      _ = logNegInt := by
          rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          rw [show 2 / m * (m / 2) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
  have hnint : Integrable n ν := ⟨hnm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn0)).2 (lt_of_le_of_lt hlint logNegInt_lt_top)⟩
  have hnI : ∫ y, n y ∂ν ≤ logNegInt.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn0) hnm.aestronglyMeasurable]
    exact ENNReal.toReal_mono logNegInt_lt_top.ne hlint
  have hlow : ∀ y, Real.log (m / 2) - n y ≤ Real.log y := fun y => by
    have := le_max_left (Real.log (m / 2) - Real.log y) 0
    simp only [hn]; linarith
  have hup : ∀ y, Real.log y ≤ |y| := fun y => by
    rw [← Real.log_abs]; exact Real.log_le_self (abs_nonneg y)
  have hid : Integrable (fun y : ℝ => |y|) ν := (IsGaussian.integrable_id (μ := ν)).abs
  have hlogint : Integrable Real.log ν := by
    refine (((integrable_const |Real.log (m / 2)|).add hnint).add hid).mono'
      Real.measurable_log.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hlow y; have h2 := neg_abs_le (Real.log (m / 2)); have h3 := hn0 y
    have h4 := abs_nonneg y; have h5 := hup y; have h6 := le_abs_self (Real.log (m / 2))
    simp only [Pi.add_apply]
    constructor <;> linarith
  refine ⟨hae, hlogint, ?_⟩
  have h1 : ∫ y, (Real.log (m / 2) - n y) ∂ν ≤ ∫ y, Real.log y ∂ν :=
    integral_mono ((integrable_const _).sub hnint) hlogint hlow
  rw [integral_sub (integrable_const _) hnint, integral_const] at h1
  simp only [probReal_univ, one_smul] at h1
  rw [Real.log_div hm.ne' two_ne_zero] at h1
  unfold cLog; linarith

/-! ### 6. Jensen for `exp` without integrability of `exp ∘ φ` -/

lemma jensen_exp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Ω → ℝ) (hφ : Integrable φ μ) :
    ENNReal.ofReal (Real.exp (∫ x, φ x ∂μ)) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ := by
  set c := ∫ x, φ x ∂μ with hc
  by_cases hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ = ∞
  · rw [hfin]; exact le_top
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (φ x)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable hφ.1
  have hint : Integrable (fun x => Real.exp (φ x)) μ := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)]
    exact lt_top_iff_ne_top.2 hfin
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have h2 : Integrable (fun x => Real.exp c * (1 + (φ x - c))) μ :=
    ((integrable_const 1).add (hφ.sub (integrable_const c))).const_mul _
  have hsub : Integrable (fun x => φ x - c) μ := hφ.sub (integrable_const c)
  have hone : ∫ x, (1 + (φ x - c)) ∂μ = 1 := by
    rw [integral_add (integrable_const 1) hsub, integral_sub hφ (integrable_const c)]
    simp [← hc]
  calc Real.exp c = ∫ x, Real.exp c * (1 + (φ x - c)) ∂μ := by
        rw [integral_const_mul, hone, mul_one]
    _ ≤ ∫ x, Real.exp (φ x) ∂μ := integral_mono h2 hint fun x => by
        have := Real.add_one_le_exp (φ x - c)
        calc Real.exp c * (1 + (φ x - c)) ≤ Real.exp c * Real.exp (φ x - c) := by
              gcongr; linarith
          _ = Real.exp (φ x) := by rw [← Real.exp_add]; ring_nf

/-! ### 7. Two small facts -/

lemma mp_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

lemma exp_two_mul_log {y : ℝ} (hy : y ≠ 0) : Real.exp (2 * Real.log y) = y ^ 2 := by
  have h : 2 * Real.log y = Real.log (y ^ 2) := by rw [Real.log_pow]; norm_num
  rw [h, Real.exp_log (by positivity)]

end F8Gauss

open F8Gauss in
/-- **[F8-GAUSS]** (positive.md §4: "Tilt the Gaussian on the tuple by the linear functional with
coefficients `u`. Its entropy relative to the original is `k/2` and its means are `1/u_a` … Jensen
after the change of measure therefore gives `log EΠ_a g_{i_a}² ≥ −Ck−2Σ_a log u_a`"). -/
theorem f8_gauss_proof : PosF8GaussStmt := by
  refine ⟨2 * cLog + 1 / 2, by linarith [cLog_nonneg], ?_⟩
  intro ι _ _ J hJ hJnn k I u hu hbar
  set P := multivariateGaussian (0 : EuclideanSpace ℝ ι) J with hP
  set m : Fin k → ℝ := fun a => (u a)⁻¹ with hm
  have hmpos : ∀ a, 0 < m a := fun a => inv_pos.2 (hu a)
  set s : ι → ℝ := fun i => ∑ a, if I a = i then u a else 0 with hs
  have hsdot : ∀ y : ι → ℝ, s ⬝ᵥ y = ∑ a, u a * y (I a) := by
    intro y
    simp only [hs, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  have hJs : ∀ a, (J *ᵥ s) (I a) = m a := by
    intro a
    have h1 : (J *ᵥ s) (I a) = ∑ b, u b * J (I a) (I b) := by
      rw [mulVec, dotProduct_comm]
      exact hsdot _
    rw [h1, hm]
    simp only
    rw [← eq_inv_of_mul_eq_one_right (hbar a)]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hsJs : s ⬝ᵥ J *ᵥ s = k := by
    rw [hsdot]
    simp only [hJs, hm]
    rw [Finset.sum_congr rfl fun a _ => mul_inv_cancel₀ (hu a).ne']
    simp
  -- the moment as a lower integral
  have hF : Integrable (fun x : EuclideanSpace ℝ ι => ∏ a, x.ofLp (I a) ^ 2) P :=
    integrable_prod_sq J I
  have hFnn : ∀ x : EuclideanSpace ℝ ι, 0 ≤ ∏ a, x.ofLp (I a) ^ 2 :=
    fun x => Finset.prod_nonneg fun a _ => sq_nonneg _
  have hF0 : 0 ≤ gaussMom J I := integral_nonneg hFnn
  have hlin : ENNReal.ofReal (gaussMom J I) =
      ∫⁻ x, ENNReal.ofReal (∏ a, x.ofLp (I a) ^ 2) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hFnn)
  have hgm : Measurable (fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (∏ a, x.ofLp (I a) ^ 2)) := by
    fun_prop
  have hCM := lintegral_mvg_shift J hJ s _ hgm
  have hshift : ∀ (x : EuclideanSpace ℝ ι) a,
      (x + toLp 2 (J *ᵥ s)).ofLp (I a) = x.ofLp (I a) + m a := by
    intro x a
    rw [WithLp.ofLp_add, Pi.add_apply]
    exact congrArg (x.ofLp (I a) + ·) (hJs a)
  -- the exponent
  set φ : EuclideanSpace ℝ ι → ℝ := fun x =>
    ∑ a, 2 * Real.log (x.ofLp (I a) + m a) - ∑ a, u a * x.ofLp (I a) - k / 2 with hφ
  have hmarg := fun a => mp_marg J hJ (I a) (m a)
  have hlogI : ∀ a, Integrable (fun x : EuclideanSpace ℝ ι => Real.log (x.ofLp (I a) + m a)) P :=
    fun a => ((hmarg a).integrable_comp Real.measurable_log.aestronglyMeasurable).2
      (log_gauss (m a) (hmpos a) _).2.1
  have hlogE : ∀ a, Real.log (m a) - cLog ≤
      ∫ x, Real.log (x.ofLp (I a) + m a) ∂P := by
    intro a
    rw [mp_integral (hmarg a) Real.measurable_log]
    exact (log_gauss (m a) (hmpos a) _).2.2
  have hlinI : ∀ a, Integrable (fun x : EuclideanSpace ℝ ι => x.ofLp (I a)) P :=
    fun a => ((mp_eval J hJ (I a)).integrable_comp measurable_id.aestronglyMeasurable).2
      IsGaussian.integrable_id
  have hlinE : ∀ a, ∫ x, x.ofLp (I a) ∂P = 0 := by
    intro a
    have h := mp_integral (mp_eval J hJ (I a)) (g := id) measurable_id
    simp only [id_eq] at h
    rw [h]
    exact integral_id_gaussianReal
  have hae : ∀ᵐ x ∂P, ∀ a, x.ofLp (I a) + m a ≠ 0 := by
    rw [ae_all_iff]
    intro a
    exact ae_of_ae_map (hmarg a).measurable.aemeasurable (p := fun y => y ≠ 0)
      (by rw [(hmarg a).map_eq]; exact (log_gauss (m a) (hmpos a) _).1)
  have hφI : Integrable φ P := by
    have h1 : Integrable (fun x : EuclideanSpace ℝ ι =>
        ∑ a, 2 * Real.log (x.ofLp (I a) + m a)) P :=
      integrable_finsetSum _ fun a _ => (hlogI a).const_mul 2
    have h2 : Integrable (fun x : EuclideanSpace ℝ ι => ∑ a, u a * x.ofLp (I a)) P :=
      integrable_finsetSum _ fun a _ => (hlinI a).const_mul (u a)
    exact (h1.sub h2).sub (integrable_const _)
  have hφE : ∑ a, 2 * (Real.log (m a) - cLog) - k / 2 ≤ ∫ x, φ x ∂P := by
    have h1 : Integrable (fun x : EuclideanSpace ℝ ι =>
        ∑ a, 2 * Real.log (x.ofLp (I a) + m a)) P :=
      integrable_finsetSum _ fun a _ => (hlogI a).const_mul 2
    have h2 : Integrable (fun x : EuclideanSpace ℝ ι => ∑ a, u a * x.ofLp (I a)) P :=
      integrable_finsetSum _ fun a _ => (hlinI a).const_mul (u a)
    have e1 : ∫ x, φ x ∂P = ∫ x, (∑ a, 2 * Real.log (x.ofLp (I a) + m a) -
        ∑ a, u a * x.ofLp (I a)) ∂P - ∫ _x, ((k : ℝ) / 2) ∂P :=
      integral_sub (h1.sub h2) (integrable_const _)
    have e2 : ∫ x, (∑ a, 2 * Real.log (x.ofLp (I a) + m a) - ∑ a, u a * x.ofLp (I a)) ∂P =
        ∫ x, ∑ a, 2 * Real.log (x.ofLp (I a) + m a) ∂P - ∫ x, ∑ a, u a * x.ofLp (I a) ∂P :=
      integral_sub h1 h2
    have e3 : ∫ x, ∑ a, 2 * Real.log (x.ofLp (I a) + m a) ∂P =
        ∑ a, ∫ x, 2 * Real.log (x.ofLp (I a) + m a) ∂P :=
      integral_finsetSum _ fun a _ => (hlogI a).const_mul 2
    have e4 : ∫ x, ∑ a, u a * x.ofLp (I a) ∂P = ∑ a, ∫ x, u a * x.ofLp (I a) ∂P :=
      integral_finsetSum _ fun a _ => (hlinI a).const_mul (u a)
    rw [e1, e2, e3, e4]
    simp only [integral_const_mul, hlinE, mul_zero, Finset.sum_const_zero, sub_zero,
      integral_const, probReal_univ, one_smul]
    have : ∑ a, 2 * (Real.log (m a) - cLog) ≤ ∑ a, 2 * ∫ x, Real.log (x.ofLp (I a) + m a) ∂P :=
      Finset.sum_le_sum fun a _ => by linarith [hlogE a]
    linarith
  -- pointwise identity on the full-measure event
  have hpt : ∀ᵐ x ∂P, ENNReal.ofReal (Real.exp (φ x)) ≤
      ENNReal.ofReal (Real.exp (-(s ⬝ᵥ x.ofLp) - (s ⬝ᵥ J *ᵥ s) / 2)) *
        ENNReal.ofReal (∏ a, (x + toLp 2 (J *ᵥ s)).ofLp (I a) ^ 2) := by
    filter_upwards [hae] with x hx
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply le_of_eq
    congr 1
    rw [hsJs]
    simp only [hshift, hsdot]
    have hprod : ∏ a, (x.ofLp (I a) + m a) ^ 2 =
        Real.exp (∑ a, 2 * Real.log (x.ofLp (I a) + m a)) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun a _ => (exp_two_mul_log (hx a)).symm
    rw [hprod, ← Real.exp_add, hφ]
    congr 1
    ring
  -- assemble
  have hmain : ENNReal.ofReal (Real.exp (-(((2 * cLog + 1 / 2) : ℝ) * k)) * ∏ a, (u a ^ 2)⁻¹) ≤
      ENNReal.ofReal (gaussMom J I) := by
    rw [hlin, hCM]
    refine le_trans ?_ (lintegral_mono_ae hpt)
    refine le_trans ?_ (jensen_exp P φ hφI)
    apply ENNReal.ofReal_le_ofReal
    have hprodm : ∏ a, (u a ^ 2)⁻¹ = Real.exp (∑ a, 2 * Real.log (m a)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [exp_two_mul_log (hmpos a).ne', hm]
      simp only [inv_pow]
    rw [hprodm, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hsum : ∑ a, 2 * (Real.log (m a) - cLog) = ∑ a, 2 * Real.log (m a) - 2 * cLog * k := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  exact (ENNReal.ofReal_le_ofReal_iff hF0).1 hmain

end CritFPTAS.SCPositive

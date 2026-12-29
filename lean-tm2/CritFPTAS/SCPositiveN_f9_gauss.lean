import CritFPTAS.SCPositiveSplit
import CritFPTAS.IntegT4Spec
import Mathlib.Probability.Independence.Integration

/-!
# SC-POSITIVE node `[F9-GAUSS]` (sorry-free, unconditional)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14.1 (node table), §14.2 (hint
"F9-GAUSS"), §16 (round-1 prover result). Proves `f9_gauss_proof : PosF9GaussStmt`, the frozen
statement of `SCPositiveSplit.lean:252` (sha256 `0c0e53a5…`); `may_assume` is empty, so the theorem
has no hypotheses. AI work, not human-reviewed.

Source (positive.md §4, (F9)): "Expanding the exponential with nonnegative terms and using the
bounded norm of `J` now gives, for a small enough absolute `c>0`, `log E_μ exp(c‖X‖²) ≤ C(Θ+Tr J)`";
the Gaussian side is `E exp(c‖g‖²) ≤ exp(C Tr J)` for `g ∼ N(0,J)`, `‖J‖ ≤ C_J`.

Proof (constants `c = 1/(4(C_J+1))`, `C = 2c`, fixed before `ι`, `J`: P16).
* `multivariateGaussian 0 J` is the image of `stdGaussian` under `x ↦ 0 + √J x`
  (its definition), and `stdGaussian` is the image of `Π_j N(0,1)` under `z ↦ Σ_j z_j b_j` for the
  orthonormal eigenbasis `b = hJ.1.eigenvectorBasis` (`stdGaussian_eq_map_pi_orthonormalBasis`);
  two `lintegral_map`s.
* `‖√J Σ_j z_j b_j‖² = w·Jw = Σ_j λ_j z_j²` (`f9g_quad`: `√J√J = J`, `(√J)ᵀ = √J`,
  `J b_j = λ_j b_j`, orthonormality `CritFPTAS.I4.onb_pair`).
* The integrand is `Π_j e^{cλ_j z_j²}`; the coordinates are independent under the product measure
  (`iIndepFun_pi`), so the lower integral is `Π_j ∫⁻ e^{cλ_j t²} dN(0,1)` (`f9g_pi_prod`).
* One dimension (`f9g_one_dim`): for `0 ≤ a ≤ 1/4`,
  `∫⁻ e^{at²} dN(0,1) = (2π)^{-1/2} √(π/(1/2−a)) = (1−2a)^{-1/2} ≤ e^{2a}`
  (`integral_gaussian`; `(1+4a)(1−2a) ≥ 1`).
* `0 ≤ λ_j` (PSD) and `λ_j ≤ C_J` (Rayleigh hypothesis at `s = b_j`, `f9g_eig_le`), so
  `a = cλ_j ∈ [0, 1/4]`; the product is `≤ exp(2c Σ_j λ_j) = exp(C Tr J)`
  (`Matrix.IsHermitian.trace_eq_sum_eigenvalues`).

Reused: Mathlib `ProbabilityTheory.multivariateGaussian`, `stdGaussian_eq_map_pi_orthonormalBasis`,
`MeasureTheory.lintegral_map`, `ProbabilityTheory.iIndepFun_pi`,
`ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun`,
`MeasureTheory.measurePreserving_eval`, `MeasurePreserving.lintegral_comp`,
`gaussianReal_of_var_ne_zero`, `gaussianPDF_def`, `gaussianPDFReal`,
`lintegral_withDensity_eq_lintegral_mul`, `ofReal_integral_eq_lintegral_ofReal`,
`integrable_exp_neg_mul_sq`, `integral_gaussian`, `Matrix.IsHermitian.eigenvectorBasis`,
`eigenvalues`, `mulVec_eigenvectorBasis`, `trace_eq_sum_eigenvalues`,
`Matrix.PosSemidef.eigenvalues_nonneg`, `CFC.sqrt_mul_sqrt_self`, `CFC.sqrt_nonneg`,
`IsSelfAdjoint.of_nonneg`, `Matrix.ofLp_toEuclideanCLM`, `ENNReal.ofReal_prod_of_nonneg`,
`Real.exp_sum`, `Real.add_one_le_exp`, `Real.sqrt_le_left`, `Finset.prod_le_prod'`;
root `CritFPTAS.I4.onb_ortho`, `CritFPTAS.I4.onb_pair` (`IntegT4Spec.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder

namespace CritFPTAS.SCPositive

/-- `(2π)^{-1/2} √(π/(1/2−a)) = (1−2a)^{-1/2} ≤ e^{2a}` for `0 ≤ a ≤ 1/4`. -/
lemma f9g_scalar {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) :
    (√(2 * Real.pi))⁻¹ * √(Real.pi / (1 / 2 - a)) ≤ Real.exp (2 * a) := by
  have hb : 0 < 1 / 2 - a := by linarith
  have h1 : (√(2 * Real.pi))⁻¹ * √(Real.pi / (1 / 2 - a)) = √(1 / (1 - 2 * a)) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 (by positivity))]
    congr 1
    have : 1 - 2 * a ≠ 0 := by linarith
    field_simp
  rw [h1, Real.sqrt_le_left (Real.exp_pos _).le, sq, ← Real.exp_add,
    div_le_iff₀ (by linarith)]
  have := Real.add_one_le_exp (2 * a + 2 * a)
  nlinarith

/-- One-dimensional Gaussian bound: `∫⁻ e^{at²} dN(0,1) ≤ e^{2a}` for `0 ≤ a ≤ 1/4`. -/
lemma f9g_one_dim {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (a * t ^ 2)) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (2 * a)) := by
  have hb : 0 < 1 / 2 - a := by linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hpt : ∀ t : ℝ, (gaussianPDF 0 1 * fun t => ENNReal.ofReal (Real.exp (a * t ^ 2))) t =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * t ^ 2)) := by
    intro t
    simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 1; congr 1; congr 1
    ring
  rw [lintegral_congr fun t => hpt t,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_neg_mul_sq hb).const_mul _) (ae_of_all _ fun t => by positivity),
    integral_const_mul, integral_gaussian]
  exact ENNReal.ofReal_le_ofReal (f9g_scalar ha0 ha)

/-- Rayleigh bound: every eigenvalue of `J` is `≤ C_J` under the quadratic-form hypothesis of
[F9-GAUSS] (test vector the eigenvector itself). -/
lemma f9g_eig_le {ι : Type} [Fintype ι] [DecidableEq ι] {J : Matrix ι ι ℝ} (hJ : J.IsHermitian)
    {CJ : ℝ} (hRay : ∀ s : ι → ℝ, ∑ i, ∑ j, s i * J i j * s j ≤ CJ * ∑ i, s i ^ 2) (k : ι) :
    hJ.eigenvalues k ≤ CJ := by
  set s : ι → ℝ := ⇑(hJ.eigenvectorBasis k) with hs
  have hev : J *ᵥ s = hJ.eigenvalues k • s := hJ.mulVec_eigenvectorBasis k
  have hnorm : ∑ i, s i ^ 2 = 1 := by
    have := CritFPTAS.I4.onb_ortho hJ.eigenvectorBasis k k
    rw [if_pos rfl] at this
    simpa [sq, hs] using this
  have hlhs : ∑ i, ∑ j, s i * J i j * s j = hJ.eigenvalues k * ∑ i, s i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := congrFun hev i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    rw [show ∑ j, s i * J i j * s j = s i * ∑ j, J i j * s j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hi]
    ring
  have h := hRay s
  rw [hlhs, hnorm] at h
  simpa using h

/-- `‖√J (Σ_j z_j b_j)‖² = Σ_j λ_j z_j²` for the orthonormal eigenbasis `b` of a PSD `J`. -/
lemma f9g_quad {ι : Type} [Fintype ι] [DecidableEq ι] {J : Matrix ι ι ℝ} (hJ : J.PosSemidef)
    (z : ι → ℝ) :
    ∑ i, ((0 + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt J)
        (∑ j, z j • hJ.1.eigenvectorBasis j)).ofLp i) ^ 2 =
      ∑ j, hJ.1.eigenvalues j * z j ^ 2 := by
  set U := hJ.1.eigenvectorBasis with hU
  set lam := hJ.1.eigenvalues with hlam
  set S := CFC.sqrt J with hSdef
  set w : ι → ℝ := (∑ j, z j • U j).ofLp with hwdef
  have hSS : S * S = J := CFC.sqrt_mul_sqrt_self J hJ.nonneg
  have hST : Sᵀ = S := by
    have h : star S = S := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg J)
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hw' : w = ∑ k, z k • ⇑(U k) := by
    rw [hwdef, WithLp.ofLp_sum]
    simp
  have hw : ∀ p, w p = ∑ k, z k * U k p := by
    intro p; rw [hw']; simp [Finset.sum_apply]
  have hJw : ∀ p, (J *ᵥ w) p = ∑ k, (z k * lam k) * U k p := by
    intro p
    rw [hw', mulVec_sum]
    simp only [mulVec_smul, hU, hlam, hJ.1.mulVec_eigenvectorBasis, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  calc ∑ i, ((0 + toEuclideanCLM (𝕜 := ℝ) S (∑ j, z j • U j)).ofLp i) ^ 2
      = (S *ᵥ w) ⬝ᵥ (S *ᵥ w) := by
        simp only [zero_add, ofLp_toEuclideanCLM, dotProduct, sq, hwdef]
    _ = w ⬝ᵥ (J *ᵥ w) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hST, mulVec_mulVec, hSS, dotProduct_comm]
    _ = ∑ p, (∑ k, z k * U k p) * (∑ l, (z l * lam l) * U l p) := by
        simp only [dotProduct, hw, hJw]
    _ = ∑ k, z k * (z k * lam k) := CritFPTAS.I4.onb_pair U _ _
    _ = ∑ j, lam j * z j ^ 2 := Finset.sum_congr rfl fun k _ => by ring

/-- Lower integral of a coordinatewise product under an i.i.d. product measure. -/
lemma f9g_pi_prod {ι : Type} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : ι → ℝ → ENNReal) (hX : ∀ j, Measurable (X j)) :
    ∫⁻ z : ι → ℝ, ∏ j, X j (z j) ∂(Measure.pi fun _ : ι => μ) = ∏ j, ∫⁻ t, X j t ∂μ := by
  have hind : iIndepFun (fun j (z : ι → ℝ) => X j (z j)) (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (μ := fun _ : ι => μ) (X := X) fun j => (hX j).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun j (z : ι → ℝ) => X j (z j))
      hind (fun j => (hX j).comp (measurable_pi_apply j))]
  exact Finset.prod_congr rfl fun j _ =>
    (measurePreserving_eval (fun _ : ι => μ) j).lintegral_comp (hX j)

/-- **[F9-GAUSS]** (proof of the frozen node `f9_gauss`, `SCPositiveSplit.lean:252`). -/
theorem f9_gauss_proof : PosF9GaussStmt := by
  intro CJ hCJ
  refine ⟨1 / (4 * (CJ + 1)), 2 * (1 / (4 * (CJ + 1))), by positivity, by positivity, ?_⟩
  intro ι _ _ J hJ hRay
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (4 * (CJ + 1)) := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨U, hU⟩ : ∃ U, U = hJ.1.eigenvectorBasis := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = hJ.1.eigenvalues := ⟨_, rfl⟩
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => hlam ▸ hJ.eigenvalues_nonneg j
  have hlamC : ∀ j, lam j ≤ CJ := fun j => hlam ▸ f9g_eig_le hJ.1 hRay j
  have ha0 : ∀ j, 0 ≤ c * lam j := fun j => mul_nonneg hc0.le (hlam0 j)
  have ha1 : ∀ j, c * lam j ≤ 1 / 4 := by
    intro j
    calc c * lam j ≤ c * (CJ + 1) := mul_le_mul_of_nonneg_left (by linarith [hlamC j]) hc0.le
      _ = 1 / 4 := by rw [hc]; field_simp
  obtain ⟨X, hX⟩ : ∃ X : ι → ℝ → ENNReal,
      X = fun j t => ENNReal.ofReal (Real.exp (c * lam j * t ^ 2)) := ⟨_, rfl⟩
  have hXm : ∀ j, Measurable (X j) := fun j => by rw [hX]; fun_prop
  rw [multivariateGaussian, lintegral_map (by fun_prop) (by fun_prop),
    stdGaussian_eq_map_pi_orthonormalBasis U, lintegral_map (by fun_prop) (by fun_prop)]
  have hpt : ∀ z : ι → ℝ,
      ENNReal.ofReal (Real.exp (c * ∑ i, ((0 + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt J)
        (∑ j, z j • U j)).ofLp i) ^ 2)) = ∏ j, X j (z j) := by
    intro z
    rw [hU, f9g_quad hJ z, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le]
    exact Finset.prod_congr rfl fun j _ => by rw [hX, hlam]; congr 2; ring
  rw [lintegral_congr fun z => hpt z, f9g_pi_prod (gaussianReal 0 1) X hXm]
  calc ∏ j, ∫⁻ t, X j t ∂(gaussianReal 0 1)
      ≤ ∏ j, ENNReal.ofReal (Real.exp (2 * (c * lam j))) :=
        Finset.prod_le_prod' fun j _ => by rw [hX]; exact f9g_one_dim (ha0 j) (ha1 j)
    _ = ENNReal.ofReal (Real.exp (2 * c * J.trace)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le, ← Real.exp_sum,
          hJ.1.trace_eq_sum_eigenvalues, Finset.mul_sum, hlam]
        simp only [RCLike.ofReal_real_eq_id, id]
        congr 2
        exact Finset.sum_congr rfl fun j _ => by ring

end CritFPTAS.SCPositive

end

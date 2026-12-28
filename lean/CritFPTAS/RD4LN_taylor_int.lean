import CritFPTAS.RD4LDefs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Proof of node `taylor_int` (`RD4LN_taylor_int`, sorry-free)

Source: `AHRDModel.lean:94`; `RD4LDefs.lean:617` (`NTaylorInt`); Cauchy derivative estimate
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) and parametric differentiation
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
-/

noncomputable section

namespace CritFPTAS.RD4L

open Filter MeasureTheory Metric CritFPTAS.AH
open scoped Topology

private lemma norm_deriv_le_cauchy {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball 0 r))
    (hb : ∀ v ∈ ball (0 : ℂ) r, ‖f v‖ ≤ M)
    {v : ℂ} (hv : v ∈ ball (0 : ℂ) (r / 2)) :
    ‖deriv f v‖ ≤ M / (r / 4) := by
  have hsub : closedBall v (r / 4) ⊆ ball (0 : ℂ) r := by
    intro z hz
    rw [mem_ball_zero_iff] at hv ⊢
    rw [mem_closedBall, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - v) + v‖ := by ring_nf
      _ ≤ ‖z - v‖ + ‖v‖ := norm_add_le _ _
      _ < r / 4 + r / 2 := add_lt_add_of_le_of_lt hz hv
      _ < r := by linarith
  have hdiff : DiffContOnCl ℂ f (ball v (r / 4)) :=
    (hd.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdiff
    (fun z hz => hb z (hsub (sphere_subset_closedBall hz)))

private lemma aestronglyMeasurable_deriv_of_ball {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : Ω → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ ω, DifferentiableOn ℂ (F ω) (ball 0 r))
    (hm : ∀ v ∈ ball (0 : ℂ) r, AEStronglyMeasurable (fun ω => F ω v) μ)
    {v : ℂ} (hv : v ∈ ball (0 : ℂ) (r / 2)) :
    AEStronglyMeasurable (fun ω => deriv (F ω) v) μ := by
  let h : ℕ → ℂ := fun n => (((r / 4) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)
  have hh_pos : ∀ n : ℕ, 0 < (r / 4) * (1 / ((n : ℝ) + 1)) := fun n => by positivity
  have hh_ne : ∀ n : ℕ, h n ≠ 0 := fun n => Complex.ofReal_ne_zero.mpr (hh_pos n).ne'
  have hh_mem : ∀ n : ℕ, v + h n ∈ ball (0 : ℂ) r := by
    intro n
    rw [mem_ball_zero_iff] at hv ⊢
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hnorm : ‖h n‖ = (r / 4) * (1 / ((n : ℝ) + 1)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hh_pos n).le]
    calc ‖v + h n‖ ≤ ‖v‖ + ‖h n‖ := norm_add_le _ _
      _ < r / 2 + (r / 4) * 1 := by
          rw [hnorm]
          exact add_lt_add_of_lt_of_le hv (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ < r := by linarith
  have hh_tendsto : Tendsto h atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => hh_ne n)
    have ht0 : Tendsto (fun n : ℕ => (r / 4) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 4)
    have ht0c : Tendsto h atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp ht0
    rwa [Complex.ofReal_zero] at ht0c
  have hv_r : v ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith) hv
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n ω => (h n)⁻¹ • (F ω (v + h n) - F ω v))
    (fun n => ((hm (v + h n) (hh_mem n)).sub (hm v hv_r)).const_smul (h n)⁻¹)
    (Eventually.of_forall fun ω => ?_)
  have hda : HasDerivAt (F ω) (deriv (F ω) v) v :=
    ((hd ω).differentiableAt (isOpen_ball.mem_nhds hv_r)).hasDerivAt
  exact hda.tendsto_slope_zero.comp hh_tendsto

private lemma iteratedDeriv_integral_ball {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∀ β : ℕ, ∀ (F : Ω → ℂ → ℂ) (r M : ℝ),
      0 < r →
      (∀ ω, DifferentiableOn ℂ (F ω) (ball 0 r)) →
      (∀ ω, ∀ v ∈ ball (0 : ℂ) r, ‖F ω v‖ ≤ M) →
      (∀ v ∈ ball (0 : ℂ) r, AEStronglyMeasurable (fun ω => F ω v) μ) →
      Integrable (fun ω => iteratedDeriv β (F ω) 0) μ ∧
        iteratedDeriv β (fun v => ∫ ω, F ω v ∂μ) 0 = ∫ ω, iteratedDeriv β (F ω) 0 ∂μ
  | 0, F, r, M, hr, _, hb, hm => by
      refine ⟨?_, by simp⟩
      simpa only [iteratedDeriv_zero] using
        Integrable.of_bound (hm 0 (mem_ball_self hr)) M
          (Eventually.of_forall fun ω => hb ω 0 (mem_ball_self hr))
  | β + 1, F, r, M, hr, hd, hb, hm => by
      have hr2 : 0 < r / 2 := half_pos hr
      have hsub : ball (0 : ℂ) (r / 2) ⊆ ball (0 : ℂ) r := ball_subset_ball (by linarith)
      have hd' : ∀ ω, DifferentiableOn ℂ (deriv (F ω)) (ball 0 (r / 2)) :=
        fun ω => ((hd ω).deriv isOpen_ball).mono hsub
      have hb' : ∀ ω, ∀ v ∈ ball (0 : ℂ) (r / 2), ‖deriv (F ω) v‖ ≤ M / (r / 4) :=
        fun ω v hv => norm_deriv_le_cauchy hr (hd ω) (hb ω) hv
      have hm' : ∀ v ∈ ball (0 : ℂ) (r / 2), AEStronglyMeasurable (fun ω => deriv (F ω) v) μ :=
        fun v hv => aestronglyMeasurable_deriv_of_ball hr hd hm hv
      have hderiv_eq : ∀ v ∈ ball (0 : ℂ) (r / 2),
          deriv (fun z => ∫ ω, F ω z ∂μ) v = ∫ ω, deriv (F ω) v ∂μ := by
        intro v hv
        have hv_r : v ∈ ball (0 : ℂ) r := hsub hv
        have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun z ω => F ω z) (F' := fun z ω => deriv (F ω) z)
          (s := ball (0 : ℂ) (r / 2)) (bound := fun _ : Ω => M / (r / 4))
          (isOpen_ball.mem_nhds hv)
          (eventually_of_mem (isOpen_ball.mem_nhds hv_r) hm)
          (Integrable.of_bound (hm v hv_r) M (Eventually.of_forall fun ω => hb ω v hv_r))
          (hm' v hv)
          (Eventually.of_forall fun ω z hz => hb' ω z hz)
          (integrable_const _)
          (Eventually.of_forall fun ω z hz =>
            ((hd ω).differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt)
        exact hres.2.deriv
      obtain ⟨hInt, hEq⟩ := iteratedDeriv_integral_ball μ β (fun ω => deriv (F ω)) (r / 2)
        (M / (r / 4)) hr2 hd' hb' hm'
      have hev : deriv (fun z => ∫ ω, F ω z ∂μ) =ᶠ[𝓝 (0 : ℂ)] (fun z => ∫ ω, deriv (F ω) z ∂μ) :=
        eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr2)) hderiv_eq
      refine ⟨by simpa [iteratedDeriv_succ'] using hInt, ?_⟩
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq β, hEq]
      simp [iteratedDeriv_succ']

/-- D2: Taylor coefficients commute with parametric integrals of bounded holomorphic functions
(`AHRDModel.lean:94`; `RD4LDefs.lean:617`). -/
theorem taylor_int_proof : NTaylorInt := by
  intro Ω _ μ _ F r M hr hd hb hm β
  obtain ⟨hInt, hEq⟩ := iteratedDeriv_integral_ball μ β F r M hr hd hb hm
  refine ⟨hInt.const_mul _, ?_⟩
  simp only [taylorCoef, hEq, integral_const_mul]

end CritFPTAS.RD4L

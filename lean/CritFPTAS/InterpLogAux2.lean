import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Auxiliary lemma for `CritFPTAS.InterpLog`: Cauchy's estimate for scalar power series

If `G w = ∑ b m w^m` for `‖w‖ < R` and `‖G‖ ≤ B` on the circle of radius `ρ ∈ (0, R)`, then
`‖b m‖ ≤ B / ρ^m`.  We identify `ofScalars b` with `cauchyPowerSeries G 0 ρ` by uniqueness of
one-variable power series and use `norm_cauchyPowerSeries_le`.
-/

namespace CritFPTAS.InterpLogAux

open Complex Filter Topology

/-- **Cauchy's estimate** for a scalar power series bounded on a circle. -/
theorem norm_coeff_le_of_sphere {b : ℕ → ℂ} {G : ℂ → ℂ} {R ρ B : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hG : ∀ w : ℂ, ‖w‖ < R → HasSum (fun m => b m * w ^ m) (G w))
    (hB : ∀ w : ℂ, ‖w‖ = ρ → ‖G w‖ ≤ B) (m : ℕ) : ‖b m‖ ≤ B / ρ ^ m := by
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ b with hp
  have hpn : ∀ n, ‖p n‖ = ‖b n‖ := fun n => FormalMultilinearSeries.ofScalars_norm ℂ b n
  have hpapp : ∀ (n : ℕ) (y : ℂ), (p n fun _ => y) = b n * y ^ n := fun n y => by
    rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  set ρ' : ℝ := (ρ + R) / 2 with hρ'
  have hρρ' : ρ < ρ' := by linarith
  have hρ'R : ρ' < R := by linarith
  have hρ'0 : 0 < ρ' := by linarith
  set t : NNReal := ⟨ρ', hρ'0.le⟩ with ht
  have htρ : (t : ℝ) = ρ' := rfl
  have hrad : (t : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_tendsto (l := 0) ?_
    have hs := (hG (ρ' : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ'0]; exact hρ'R)).summable
    have hs' := hs.tendsto_atTop_zero
    rw [tendsto_zero_iff_norm_tendsto_zero] at hs'
    convert hs' using 2 with n
    rw [hpn, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ'0, htρ]
  have hmem : ∀ y : ℂ, ‖y‖ < ρ' → y ∈ Metric.eball (0 : ℂ) t := by
    intro y hy
    rw [mem_eball_zero_iff, enorm_eq_nnnorm, ENNReal.coe_lt_coe]
    exact_mod_cast hy
  have hball : HasFPowerSeriesOnBall G p 0 t := by
    refine ⟨hrad, ?_, ?_⟩
    · simp only [ENNReal.coe_pos]; exact_mod_cast hρ'0
    · intro y hy
      rw [zero_add]
      simp_rw [hpapp]
      apply hG
      rw [mem_eball_zero_iff, enorm_eq_nnnorm, ENNReal.coe_lt_coe] at hy
      have : ‖y‖ < ρ' := by exact_mod_cast hy
      linarith
  have hd : DifferentiableOn ℂ G (Metric.closedBall (0 : ℂ) (⟨ρ, hρ.le⟩ : NNReal)) := by
    refine hball.differentiableOn.mono fun y hy => hmem y ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    exact lt_of_le_of_lt hy hρρ'
  have hc := hd.hasFPowerSeriesOnBall (show (0 : NNReal) < ⟨ρ, hρ.le⟩ from hρ)
  have heq : p = cauchyPowerSeries G 0 ρ :=
    hball.hasFPowerSeriesAt.eq_formalMultilinearSeries hc.hasFPowerSeriesAt
  have hI : (∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap 0 ρ θ)‖) ≤ B * (2 * Real.pi) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * Real.pi) (C := B) (f := fun θ => ‖G (circleMap 0 ρ θ)‖)
      (fun θ _ => by
        rw [norm_norm]; exact hB _ (by rw [norm_circleMap_zero, abs_of_pos hρ]))
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
    exact (Real.le_norm_self _).trans h1
  have hcp := norm_cauchyPowerSeries_le G 0 ρ m
  rw [← heq, hpn, abs_of_pos hρ] at hcp
  calc ‖b m‖ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap 0 ρ θ)‖) *
        ρ⁻¹ ^ m := hcp
    _ ≤ ((2 * Real.pi)⁻¹ * (B * (2 * Real.pi))) * ρ⁻¹ ^ m := by
        gcongr
    _ = B / ρ ^ m := by
        have : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
        rw [inv_pow, div_eq_mul_inv]
        field_simp

end CritFPTAS.InterpLogAux

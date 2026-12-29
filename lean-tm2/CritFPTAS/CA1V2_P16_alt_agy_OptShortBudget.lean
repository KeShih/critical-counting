import CritFPTAS.CA1V2_P16_alt_agy_OptShortTube
import CritFPTAS.CA1V2_P16_alt_agy_OptShortL1

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option autoImplicit false
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

lemma shPrice_majorant : C_4a_l1 hd ε h ≤ D0.shortStaticPrice hd ε h := by
  let P := optPref hd ε h *
      Real.exp (δOpt hd ε * ((D0.gap d (D0.small hd ε) + 1 : ℕ) : ℝ))
  let B := optDegBase4a hd ε h
  let A := D0.shortStaticCoeff hd ε h
  let F := Real.exp (D0.small hd ε + D0.tube hd ε h)
  have hA : C_4a_l1 hd ε h = A * F * P * B ^ 2 := by
    let e0 := D0.small hd ε / (2 * D0.tagPrice d (D0.small hd ε))
    let C := 2 * (d : ℝ) * (d : ℝ) * SCAn.A20.a20C e0 * D0.outputConst d * C_altDiff hd ε h
    let I := (1 - optLRate4a hd ε)⁻¹
    let J := (1 - optGRate4a hd ε * Real.exp (6 * shLoss d))⁻¹
    let K := (1 - Real.exp (-(cAlt d / 2)))⁻¹
    let U := shGapConst hd ε
    change ((d : ℝ) - 1) * (C * F * P) * (2 * B ^ 2) * I * J * K * U =
      ((d : ℝ) - 1) * C * 2 * I * J * K * U * F * P * B ^ 2
    ring
  have ht : D0.tube hd ε h ≤ 1 := (D0.tube_le_forecastCap hd ε h).trans (min_le_left _ _)
  have hB : 0 ≤ B := mul_nonneg (optDegBase_nonneg hd ε h) (Real.exp_pos _).le
  have hP : 0 ≤ P := mul_nonneg (optPref_pos hd ε h).le (Real.exp_pos _).le
  have hF : 0 ≤ F := (Real.exp_pos _).le
  have hF' : F ≤ Real.exp (D0.small hd ε + 1) := Real.exp_le_exp.mpr (by linarith only [ht])
  have hB' := (shDeg_le hd ε h).trans (ETilt.base_le hd ε h)
  have hP' := shPref_le hd ε h
  rw [hA]
  exact mul_le_mul (mul_le_mul (mul_le_mul (le_abs_self A) hF' hF (abs_nonneg A))
    hP' hP (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) (pow_le_pow_left₀ hB hB' 2)
      (sq_nonneg B) (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hP.trans hP'))

theorem shPrice_le (ht : D0.tube hd ε h ≤ D0.shortStaticCap hd ε h) :
    C_4a_l1 hd ε h * D0.tube hd ε h ^ 2 ≤ (D0.tolerance hd ε h).χ / 256 := by
  let D := 1 + |D0.shortStaticPrice hd ε h|
  have hD : 0 < D := by unfold D; positivity
  have hχ := (D0.tolerance_pos hd ε h).1
  have hC : C_4a_l1 hd ε h ≤ D := (shPrice_majorant hd ε h).trans
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  have hT : D0.tube hd ε h ^ 2 ≤ (D0.tolerance hd ε h).χ / (256 * D) := by
    refine (pow_le_pow_left₀ (D0.tube_pos hd ε h).le ht 2).trans_eq ?_
    exact Real.sq_sqrt (div_nonneg hχ.le (mul_pos (by norm_num : (0 : ℝ) < 256) hD).le)
  refine (mul_le_mul hC hT (sq_nonneg _) hD.le).trans_eq ?_
  field_simp

end CritFPTAS.CA1V2J.P16.altAgy

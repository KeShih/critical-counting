import CritFPTAS.CA1V2_P16K3_ForecastCap

/-! The degree comparison at radius one leaves a factor of two in both prices. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX
open altAgy

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open private scalar_bounds from CritFPTAS.CA1V2_P16K3_ForecastCap

private theorem degree_gain {t k a : ℝ} (s : ℝ) (ht : t ≤ 1 / 2) (hk : 0 ≤ k) (ha : 0 ≤ a) :
    2 * (a * Real.exp ((s + t) * k + 2 * t)) ≤ a * Real.exp ((s + 1) * k + 2 * 1) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ha
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [ht, mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith only [ht]) hk]

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

private theorem prices_twice (ht : D0.tube hd ε h ≤ 1 / 2) :
    optDegBase hd ε h ≤ D0.forecastDeg hd ε ∧
    2 * C_rPred hd ε h ≤ D0.forecastVar hd ε h ∧
    2 * C_disc hd ε h ≤ D0.forecastDisc hd ε h := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 := sub_nonneg.mpr hd'
  have hs := optTilt_pos hd ε
  have hs1 := sub_pos.mpr (optTilt_lt_one hd ε h)
  have hdg2 : 2 * optDegBase hd ε h ≤ D0.forecastDeg hd ε := by
    have hB : 0 ≤ ((d : ℝ) - 1) * |D0.proj5 hd ε| := mul_nonneg hd0 (abs_nonneg _)
    unfold optDegBase D0.forecastDeg D0.namedG
    dsimp only
    exact degree_gain _ ht (by positivity) (by positivity)
  have hdg : optDegBase hd ε h ≤ D0.forecastDeg hd ε :=
    le_trans (le_mul_of_one_le_left (optDegBase_nonneg hd ε h) (by norm_num : (1:ℝ) ≤ 2)) hdg2
  have ht1 : D0.tube hd ε h ≤ 1 := by linarith only [ht]
  have hpf : optPref hd ε h ≤ D0.forecastPref hd ε := by
    unfold optPref D0.forecastPref
    dsimp only
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    gcongr
  have hn : n16ASumConst hd ε h ≤ D0.forecastN16 hd ε h := by
    have hδ : 0 < (D0.stops hd ε h).δW := by
      change 0 < D0.levelRate hd / 16
      exact div_pos (D0.levelRate_pos hd) (by norm_num)
    have hq := inv_pos.mpr (sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hδ))))
    unfold n16ASumConst D0.forecastN16 altAgyR2.statConst
    exact max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ht1) hq.le)) le_rfl
  have hL := inv_pos.mpr (sub_pos.mpr (optLRate_lt_one hd ε h))
  have hG := inv_pos.mpr (sub_pos.mpr (optGRate_lt_one hd ε))
  have hdg0 := optDegBase_nonneg hd ε h
  have hpf0 := optPref_pos hd ε h
  have hn0 := n16ASumConst_nonneg hd ε h
  have hdg1 := hdg0.trans hdg
  have hpf1 := hpf0.le.trans hpf
  have hn1 := hn0.trans hn
  let L := (1 - optLRate hd ε)⁻¹
  let G := (1 - optGRate hd ε)⁻¹
  have hL0 : 0 < L := hL
  have hG0 : 0 < G := hG
  refine ⟨hdg, ?_, ?_⟩
  · change 2 * ((d : ℝ) * (2 * optPref hd ε h * optDegBase hd ε h * L * G) * n16ASumConst hd ε h) ≤
      (d : ℝ) * (2 * D0.forecastPref hd ε * D0.forecastDeg hd ε * L * G) * D0.forecastN16 hd ε h
    calc
      _ = (d : ℝ) * (2 * optPref hd ε h * (2 * optDegBase hd ε h) * L * G) * n16ASumConst hd ε h := by ring
      _ ≤ _ := by gcongr
  · let g := D0.gap d (D0.small hd ε)
    let k := D0.span d (D0.small hd ε) + 2 * g + 4
    let A := 8 * (k : ℝ) * L * G + 4 * L ^ 2 * G + 4 * L * G ^ 2 +
      2 * (4 * (g : ℝ) + 1) * L * G
    let B := Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1))
    have hA : 0 ≤ A := by unfold A; positivity
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    change 2 * (((d : ℝ) - 1) * (d : ℝ) * optPref hd ε h * n16ASumConst hd ε h *
        (optDegBase hd ε h * A) * B) ≤
      ((d : ℝ) - 1) * (d : ℝ) * D0.forecastPref hd ε * D0.forecastN16 hd ε h *
        (D0.forecastDeg hd ε * A) * B
    calc
      _ = ((d : ℝ) - 1) * (d : ℝ) * optPref hd ε h * n16ASumConst hd ε h *
        ((2 * optDegBase hd ε h) * A) * B := by ring
      _ ≤ _ := by gcongr

/-- Geometric summability, guarded variation and permanent collisions at the chosen radius. -/
theorem forecast_caps_twice :
    D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2 ∧
    4 * (2 * (2 * C_rPred hd ε h * D0.tube hd ε h) ^ 2 * (D0.envelope hd ε h + 1)) ≤
      (D0.tolerance hd ε h).ξ ∧
    4 * (2 * C_disc hd ε h * D0.tube hd ε h) ≤ (D0.tolerance hd ε h).χ / 8 := by
  have hcap := D0.tube_le_forecastCap hd ε h
  unfold D0.forecastCap at hcap
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hcap
  have ht : D0.tube hd ε h ≤ 1 / 2 := by
    refine (h₂.trans (min_le_left _ _)).trans ?_
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [abs_nonneg (D0.forecastDeg hd ε)])
  obtain ⟨hdg, hv, hc⟩ := prices_twice hd ε h ht
  exact scalar_bounds (D0.tube_pos hd ε h).le (D0.envelope_pos hd ε h).le
    (D0.tolerance_pos hd ε h).2.2.2.1 (mul_nonneg zero_le_two (C_rPred_nonneg hd ε h)) hdg hv hc h₂

end CritFPTAS.CA1V2J.P16.P16K3.NormCX
end

import CritFPTAS.CA1V2_P16_alt_agy_OptDisc

/-! Uniform forecast budgets for the B28 variation and the permanent-collision cost.
All upper prices are evaluated at the fixed radius one before choosing the tube. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX
open altAgy

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private theorem scalar_bounds {D P C a p c E t χ ξ : ℝ}
    (ht : 0 ≤ t) (he : 0 ≤ E) (hξ : 0 < ξ) (hp : 0 ≤ p)
    (ha : a ≤ D) (hv : p ≤ P) (hc : c ≤ C)
    (hcaps : t ≤ min (1 / (2 * (1 + |D|)))
      (min (Real.sqrt (ξ / (8 * (1 + P ^ 2) * (E + 1)))) (χ / (32 * (1 + |C|))))) :
    t * a ≤ 1 / 2 ∧ 4 * (2 * (p * t) ^ 2 * (E + 1)) ≤ ξ ∧ 4 * (c * t) ≤ χ / 8 := by
  obtain ⟨h₁, hrest⟩ := le_min_iff.mp hcaps
  obtain ⟨h₂, h₃⟩ := le_min_iff.mp hrest
  have hmain := (le_div_iff₀ (by positivity)).mp h₁
  have hdisc := (le_div_iff₀ (by positivity)).mp h₃
  have hvar := pow_le_pow_left₀ ht h₂ 2
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hvar
  refine ⟨?_, ?_, ?_⟩
  · have hx : a ≤ 1 + |D| :=
      (ha.trans (le_abs_self D)).trans (le_add_of_nonneg_left zero_le_one)
    rw [le_div_iff₀ (by norm_num)]
    calc
      t * a * 2 ≤ t * (1 + |D|) * 2 := by gcongr
      _ = t * (2 * (1 + |D|)) := by ring
      _ ≤ 1 := hmain
  · have hx : p ^ 2 ≤ 1 + P ^ 2 :=
      (pow_le_pow_left₀ hp hv 2).trans (le_add_of_nonneg_left zero_le_one)
    calc
      _ = t ^ 2 * (8 * p ^ 2 * (E + 1)) := by ring
      _ ≤ t ^ 2 * (8 * (1 + P ^ 2) * (E + 1)) := by gcongr
      _ ≤ ξ := hvar
  · have hx : c ≤ 1 + |C| :=
      (hc.trans (le_abs_self C)).trans (le_add_of_nonneg_left zero_le_one)
    rw [le_div_iff₀ (by norm_num)]
    calc
      4 * (c * t) * 8 ≤ 4 * ((1 + |C|) * t) * 8 := by gcongr
      _ = t * (32 * (1 + |C|)) := by ring
      _ ≤ χ := hdisc

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

private theorem price_bounds (ht : D0.tube hd ε h ≤ 1) :
    optDegBase hd ε h ≤ D0.forecastDeg hd ε ∧
    C_rPred hd ε h ≤ D0.forecastVar hd ε h ∧
    C_disc hd ε h ≤ D0.forecastDisc hd ε h := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 := sub_nonneg.mpr hd'
  have hs := optTilt_pos hd ε
  have hs1 := sub_pos.mpr (optTilt_lt_one hd ε h)
  have hdg : optDegBase hd ε h ≤ D0.forecastDeg hd ε := by
    have hB : 0 ≤ ((d : ℝ) - 1) * |D0.proj5 hd ε| := mul_nonneg hd0 (abs_nonneg _)
    unfold optDegBase D0.forecastDeg D0.namedG
    dsimp only
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    gcongr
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
      (Real.exp_le_exp.mpr ht) hq.le)) le_rfl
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
  · change (d : ℝ) * (2 * optPref hd ε h * optDegBase hd ε h * L * G) * n16ASumConst hd ε h ≤
      (d : ℝ) * (2 * D0.forecastPref hd ε * D0.forecastDeg hd ε * L * G) * D0.forecastN16 hd ε h
    gcongr
  · let g := D0.gap d (D0.small hd ε)
    let k := D0.span d (D0.small hd ε) + 2 * g + 4
    let A := 8 * (k : ℝ) * L * G + 4 * L ^ 2 * G + 4 * L * G ^ 2 +
      2 * (4 * (g : ℝ) + 1) * L * G
    let B := Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1))
    have hA : 0 ≤ A := by unfold A; positivity
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    change ((d : ℝ) - 1) * (d : ℝ) * optPref hd ε h * n16ASumConst hd ε h *
        (optDegBase hd ε h * A) * B ≤
      ((d : ℝ) - 1) * (d : ℝ) * D0.forecastPref hd ε * D0.forecastN16 hd ε h *
        (D0.forecastDeg hd ε * A) * B
    gcongr

/-- Geometric summability, guarded variation and permanent collisions at the chosen radius. -/
theorem forecast_caps :
    D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2 ∧
    4 * (2 * (C_rPred hd ε h * D0.tube hd ε h) ^ 2 * (D0.envelope hd ε h + 1)) ≤
      (D0.tolerance hd ε h).ξ ∧
    4 * (C_disc hd ε h * D0.tube hd ε h) ≤ (D0.tolerance hd ε h).χ / 8 := by
  have hcap := D0.tube_le_forecastCap hd ε h
  unfold D0.forecastCap at hcap
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hcap
  obtain ⟨hdg, hv, hc⟩ := price_bounds hd ε h h₁
  exact scalar_bounds (D0.tube_pos hd ε h).le (D0.envelope_pos hd ε h).le
    (D0.tolerance_pos hd ε h).2.2.2.1 (C_rPred_nonneg hd ε h) hdg hv hc h₂

end CritFPTAS.CA1V2J.P16.P16K3.NormCX
end

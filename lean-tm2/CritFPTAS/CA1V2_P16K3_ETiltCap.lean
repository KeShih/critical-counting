import CritFPTAS.CA1V2_P16K3_ETilt

/-! Uniform estimates for the enlarged N16E series. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy.ETilt
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

private theorem tube_small :
    D0.tube hd ε h ≤ 1 / 2 ∧ D0.small hd ε ≤ 1 / 64 := by
  have hcap : D0.tube hd ε h ≤ 1 / (2 * (1 + |D0.forecastDeg hd ε|)) :=
    (D0.tube_le_forecastCap hd ε h).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he := D0.small_le_early hd h
  have hm : D0.early hd ε ≤ (1 - thetaW d * Real.sqrt d) / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hcap.trans ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith only [abs_nonneg (D0.forecastDeg hd ε)])
  · linarith only [he, hm, mul_nonneg (thetaW_pos hd).le (Real.sqrt_nonneg (d : ℝ))]

theorem base_le : base hd ε h ≤ D0.forecastDeg hd ε := by
  obtain ⟨ht, hsm⟩ := tube_small hd ε h
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hs := optTilt_pos hd ε
  have hs1 := sub_pos.mpr (optTilt_lt_one hd ε h)
  have hB : 0 ≤ ((d : ℝ) - 1) * |D0.proj5 hd ε| :=
    mul_nonneg (sub_nonneg.mpr hd') (abs_nonneg _)
  unfold base optDegBase D0.forecastDeg D0.namedG
  dsimp only
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h0 : D0.tube hd ε h + 2 * D0.small hd ε ≤ 1 := by linarith only [ht, hsm]
  have h1 := mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α := ℝ) (D0.namedG hd ε))
  unfold D0.namedG at h1
  linarith only [h1, ht]

theorem pref_le : 4 * pref hd ε h ≤ D0.forecastPref hd ε := by
  obtain ⟨ht, hsm⟩ := tube_small hd ε h
  have hs1 := sub_pos.mpr (optTilt_lt_one hd ε h)
  let g := D0.gap d (D0.small hd ε)
  have hg₀ : 6 ≤ g := by unfold g D0.gap; exact le_max_left _ _
  have hg : (6 : ℝ) ≤ g := by exact_mod_cast hg₀
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp 3]
  have hn := mul_nonneg (optPref_pos hd ε h).le
    (Real.exp_pos (2 * D0.small hd ε * ((g + 1 + 1 : ℕ) : ℝ))).le
  refine le_trans (mul_le_mul_of_nonneg_right h4 hn) ?_
  unfold pref optPref D0.forecastPref
  dsimp only
  rw [mul_assoc _ (Real.exp _) (Real.exp _), mul_left_comm, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have ht' := mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ g by positivity)
  have hs' := mul_le_mul_of_nonneg_right hsm (show (0 : ℝ) ≤ g by positivity)
  simp only [Nat.cast_add, Nat.cast_one]
  unfold g at *
  linarith only [ht, hsm, hg, ht', hs']

theorem tube_base : D0.tube hd ε h * base hd ε h ≤ 1 / 2 := by
  have hcap : D0.tube hd ε h ≤ 1 / (2 * (1 + |D0.forecastDeg hd ε|)) :=
    (D0.tube_le_forecastCap hd ε h).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm := (le_div_iff₀ (by positivity)).mp hcap
  have h1 := (base_le hd ε h).trans (le_abs_self _)
  have hx := mul_le_mul_of_nonneg_left h1 (D0.tube_pos hd ε h).le
  linarith only [hm, hx, D0.tube_pos hd ε h]

theorem series_le :
    series hd ε h ≤ 2 * D0.forecastPref hd ε * D0.forecastDeg hd ε *
      (1 - optLRate hd ε)⁻¹ * (1 - optGRate hd ε)⁻¹ := by
  obtain ⟨⟨h₁, hL⟩, ⟨h₂, hG⟩⟩ := rates hd ε h
  have h3 := inv_pos.mpr (sub_pos.mpr h₁)
  have h4 := inv_pos.mpr (sub_pos.mpr h₂)
  have h5 := inv_pos.mpr (sub_pos.mpr (optLRate_lt_one hd ε h))
  have h6 := inv_pos.mpr (sub_pos.mpr (optGRate_lt_one hd ε))
  have h7 := pref_pos hd ε h
  have h8 := base_nn hd ε h
  have h9 := h8.trans (base_le hd ε h)
  have h10 : 0 ≤ D0.forecastPref hd ε := le_trans (by positivity) (pref_le hd ε h)
  unfold series
  calc
    _ ≤ 2 * pref hd ε h * base hd ε h * (2 * (1 - optLRate hd ε)⁻¹) *
        (2 * (1 - optGRate hd ε)⁻¹) := by gcongr
    _ = 2 * (4 * pref hd ε h) * base hd ε h * (1 - optLRate hd ε)⁻¹ *
          (1 - optGRate hd ε)⁻¹ := by ring
    _ ≤ _ := by gcongr; exacts [pref_le hd ε h, base_le hd ε h]

theorem n16_le : Real.exp (D0.tube hd ε h) ≤ n16ASumConst hd ε h ∧
    n16ASumConst hd ε h ≤ D0.forecastN16 hd ε h := by
  have hδ : 0 < (D0.stops hd ε h).δW := by
    change 0 < D0.levelRate hd / 16
    exact div_pos (D0.levelRate_pos hd) (by norm_num)
  have hq := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hδ)))
  have hq1 := (one_le_inv₀ hq).mpr (sub_le_self _ (Real.exp_pos _).le)
  have ht : D0.tube hd ε h ≤ 1 := (D0.tube_le_forecastCap hd ε h).trans (min_le_left _ _)
  unfold n16ASumConst D0.forecastN16 altAgyR2.statConst
  constructor
  · refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact le_mul_of_one_le_right (Real.exp_pos _).le hq1
  · exact max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ht) (inv_pos.mpr hq).le)) le_rfl

theorem var_le : (d : ℝ) * series hd ε h * n16ASumConst hd ε h ≤ D0.forecastVar hd ε h :=
  mul_le_mul (mul_le_mul_of_nonneg_left (series_le hd ε h) (Nat.cast_nonneg _))
    (n16_le hd ε h).2 (n16ASumConst_nonneg hd ε h)
    (mul_nonneg (Nat.cast_nonneg _) ((series_nn hd ε h).trans (series_le hd ε h)))

/-- The permanent collision kernel dominates 50 times the tilted N16E price. -/
theorem price_le : 50 * price hd ε h ≤ D0.forecastDisc hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d : ℝ) - 1 := by linarith only [hd']
  have hs := series_nn hd ε h
  have hn := (n16_le hd ε h).1
  have hpf : 0 ≤ D0.forecastPref hd ε := (show 0 ≤ 4 * pref hd ε h by
    have := pref_pos hd ε h
    positivity).trans (pref_le hd ε h)
  have hdeg := (base_nn hd ε h).trans (base_le hd ε h)
  have hn' := (n16ASumConst_nonneg hd ε h).trans (n16_le hd ε h).2
  let L := (1 - optLRate hd ε)⁻¹
  let G := (1 - optGRate hd ε)⁻¹
  have hL : 0 < L := inv_pos.mpr (sub_pos.mpr (optLRate_lt_one hd ε h))
  have hG : 0 < G := inv_pos.mpr (sub_pos.mpr (optGRate_lt_one hd ε))
  let g := D0.gap d (D0.small hd ε)
  let k := D0.span d (D0.small hd ε) + 2 * g + 4
  let K := D0.forecastDeg hd ε *
    (8 * (k : ℝ) * L * G + 4 * L ^ 2 * G + 4 * L * G ^ 2 +
      2 * (4 * (g : ℝ) + 1) * L * G)
  have hk : 50 * D0.forecastDeg hd ε * L * G ≤ K := by
    have hg₀ : 6 ≤ g := by unfold g D0.gap; exact le_max_left _ _
    have hg : (6 : ℝ) ≤ g := by exact_mod_cast hg₀
    have h50 : 50 ≤ 2 * (4 * (g : ℝ) + 1) := by linarith only [hg]
    calc
      _ = D0.forecastDeg hd ε * (50 * L * G) := by ring
      _ ≤ D0.forecastDeg hd ε * (2 * (4 * (g : ℝ) + 1) * L * G) := by gcongr
      _ ≤ K := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hdeg
  have hc : 1 ≤ SCB25.cPiB25 d := by
    unfold SCB25.cPiB25
    exact_mod_cast (by omega : 1 ≤ 2 + SCB25.piCountCK d)
  have hsq : 1 ≤ Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1)) :=
    Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hc)
      (le_add_of_nonneg_left (D0.envelope_pos hd ε h).le))
  have hsn : 2 * series hd ε h * Real.exp (D0.tube hd ε h) ≤ D0.forecastVar hd ε h := by
    refine le_trans ?_ (var_le hd ε h)
    gcongr
  have hK : 0 ≤ K := by unfold K; positivity
  calc
    _ = 25 * ((d : ℝ) - 1) * (2 * series hd ε h * Real.exp (D0.tube hd ε h)) := by
      unfold price; ring
    _ ≤ 25 * ((d : ℝ) - 1) * D0.forecastVar hd ε h :=
      mul_le_mul_of_nonneg_left hsn (by positivity)
    _ = ((d : ℝ) - 1) * (d : ℝ) * D0.forecastPref hd ε * D0.forecastN16 hd ε h *
          (50 * D0.forecastDeg hd ε * L * G) * 1 := by
      change 25 * ((d : ℝ) - 1) *
        ((d : ℝ) * (2 * D0.forecastPref hd ε * D0.forecastDeg hd ε * L * G) *
          D0.forecastN16 hd ε h) = _
      ring
    _ ≤ D0.forecastDisc hd ε h := mul_le_mul
      (mul_le_mul_of_nonneg_left hk (by positivity)) hsq zero_le_one
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hd0 (Nat.cast_nonneg d)) hpf) hn') hK)

/-- With the factor-four transfer to the enlarged score the N16E cost is below χ/400. -/
theorem price_cap :
    4 * (price hd ε h * D0.tube hd ε h) ≤ (D0.tolerance hd ε h).χ / 400 := by
  have hcap := D0.tube_le_forecastCap hd ε h
  unfold D0.forecastCap at hcap
  simp only [le_min_iff] at hcap
  have hh := (le_div_iff₀ (by positivity)).mp hcap.2.2.2
  have hm := mul_le_mul_of_nonneg_left
    ((price_le hd ε h).trans (le_abs_self _)) (D0.tube_pos hd ε h).le
  linarith only [hh, hm, D0.tube_pos hd ε h]

end CritFPTAS.CA1V2J.P16.altAgy.ETilt
end

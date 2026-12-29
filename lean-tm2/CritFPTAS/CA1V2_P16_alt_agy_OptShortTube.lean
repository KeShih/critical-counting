import CritFPTAS.CA1V2_P16_alt_agy_OptShortSum
import CritFPTAS.CA1V2_P16K3_ETiltCap

/-! The small radius required by the absolute mass bound is already
included in the forecast budget. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option autoImplicit false
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

lemma shDeg_le : optDegBase4a hd ε h ≤ ETilt.base hd ε h := by
  unfold optDegBase4a ETilt.base
  dsimp only
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (optDegBase_nonneg hd ε h)
  exact mul_le_mul_of_nonneg_right
    (show δOpt hd ε ≤ 2 * D0.small hd ε by unfold δOpt; linarith only [D0.small_pos hd h])
    (Nat.cast_nonneg _)

theorem shTube4a_le : D0.tube hd ε h * optDegBase4a hd ε h ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_left (shDeg_le hd ε h) (D0.tube_pos hd ε h).le).trans
    (ETilt.tube_base hd ε h)

lemma shPref_le : optPref hd ε h *
      Real.exp (δOpt hd ε * ((D0.gap d (D0.small hd ε) + 1 : ℕ) : ℝ)) ≤
    D0.forecastPref hd ε := by
  refine le_trans ?_ (ETilt.pref_le hd ε h)
  refine le_trans ?_ (show ETilt.pref hd ε h ≤ 4 * ETilt.pref hd ε h by
    linarith only [ETilt.pref_pos hd ε h])
  unfold ETilt.pref
  dsimp only
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (optPref_pos hd ε h).le
  exact mul_le_mul
    (show δOpt hd ε ≤ 2 * D0.small hd ε by unfold δOpt; linarith only [D0.small_pos hd h])
    (Nat.cast_le.mpr (Nat.le_succ _)) (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) (D0.small_pos hd h).le)

end CritFPTAS.CA1V2J.P16.altAgy

import CritFPTAS.CA1V2_P16K3_LinkBudget
import CritFPTAS.CA1V2_P16_alt_agy_OptShortErrBill
import CritFPTAS.CA1V2_P16K3_ShortErrPrice

/-! The short terminal price at the common radius. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ShortForm
open altAgy altAgy.ShiftedN15 LinkSum
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "s₀" => (D0.small hd ε)
local notation "t₀" => (D0.tube hd ε h)
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "b₀" => (linkB hd ε h)
local notation "R₀" => (D0.Link.gapRate hd ε)

theorem menuBase_le : menuBase hd ε h ≤ D0.ShortErr.menu hd ε h := by
  have ht : t₀ ≤ 1 := by linarith only [(tube_bounds hd ε h).1]
  change (d : ℝ) * Terminal.commonCost hd ε h *
    Real.exp (s₀ + t₀ * (2 + 5 * (D0.stopSlope hd : ℝ) + Nst_sh hd ε)) ≤
    (d : ℝ) * Terminal.commonCost hd ε h *
    Real.exp (s₀ + 1 * (2 + 5 * (D0.stopSlope hd : ℝ) + Nst_sh hd ε))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (by positivity))))
    (mul_nonneg (Nat.cast_nonneg _) (common_nn hd ε h))

theorem errPrice_le : errCost hd ε h b₀ R₀ ≤ D0.ShortErr.price hd ε h := by
  have he : 0 < (D0.layout hd ε).ε0 :=
    div_pos (D0.small_pos hd h) (mul_pos (by norm_num) (D0.tagPrice_pos hd _))
  have hd' := sub_nonneg.mpr (show (1 : ℝ) ≤ d by exact_mod_cast (by omega : 1 ≤ d))
  have ha := mul_nonneg hd' (zero_le_one.trans (SCAn.A20.one_le_a20C he))
  have hp : ETilt.pref hd ε h ≤ D0.forecastPref hd ε := by
    linarith only [ETilt.pref_pos hd ε h, ETilt.pref_le hd ε h]
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left hp ha) (menuBase_le hd ε h)
    (menuBase_nn hd ε h) (mul_nonneg ha ((ETilt.pref_pos hd ε h).le.trans hp))
  have hh := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2 * (d:ℝ))
  have hp' := (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * (d:ℝ))
    (errBase_nn hd ε h)).trans hh
  have hdeg : 0 ≤ degreePrice hd ε h b₀ :=
    mul_nonneg (linkBase_nonneg hd ε h (linkB_nn hd ε h)) (Real.exp_pos _).le
  have hc := inv_pos.mpr (sub_pos.mpr (ETilt.rates hd ε h).1.1)
  have hg := inv_pos.mpr (sub_pos.mpr (link_gap_lt hd ε h))
  have ht := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (div_pos (cAlt_pos hd) (by norm_num : (0:ℝ) < 4)))))
  have hd2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hdeg (degree_upper hd ε h) 2) (by norm_num : (0:ℝ) ≤ 2)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul hh hd2 (by positivity) hp') hc.le)
    hg.le) ht.le

theorem err_budget (hcap : t₀ ≤ D0.ShortErr.cap hd ε h) :
    errCost hd ε h b₀ R₀ * t₀ ^ 2 *
      (χ₀ / 64 + 2 * MarkerScale.coef hd ε h + 2 * C_shLoopSq hd ε) ≤ χ₀ / 128 := by
  have hχ := (D0.tolerance_pos hd ε h).1
  have hc := MarkerScale.coef_pos hd ε h
  have hl := C_shLoopSq_nonneg hd ε
  have hv := pow_le_pow_left₀ (D0.tube_pos hd ε h).le hcap 2
  unfold D0.ShortErr.cap at hv
  rw [Real.sq_sqrt (by positivity)] at hv
  have hu := (le_div_iff₀ (by positivity)).mp hv
  rw [mul_comm _ (t₀ ^ 2), mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (errPrice_le hd ε h) (by positivity)) (sq_nonneg _)).trans ?_
  change t₀ ^ 2 * D0.ShortErr.cost hd ε h ≤ _
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (le_add_of_nonneg_left zero_le_one)) (sq_nonneg _)).trans ?_
  linarith only [hu]

end CritFPTAS.CA1V2J.P16.P16K3.ShortForm
end

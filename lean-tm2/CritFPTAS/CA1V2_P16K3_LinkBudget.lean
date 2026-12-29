import CritFPTAS.CA1V2_P16K3_StopPaid
import CritFPTAS.CA1V2_P16K3_LinkTransfer
import CritFPTAS.CA1V2_P16K3_LinkTotal
import CritFPTAS.CA1V2_P16K3_ETiltCap

/-! Link budgets from the radius fixed in D0. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkSum
open altAgy altAgy.ShiftedN15 LinkForm

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "t₀" => D0.tube hd ε h
local notation "s₀" => D0.small hd ε
local notation "χ₀" => SCB25.KBDTol.χ (D0.tolerance hd ε h)
local notation "α₀" => D0.Link.alpha hd ε h
local notation "R₀" => D0.Link.gapRate hd ε
local notation "b₀" => D0.Link.budget hd ε h
local notation "p₀" => D0.Link.prefactor hd ε h

/-- The two moment systems have the very same parameters as the U5 and U3
systems used by D0, including the sparse cardinality and level caps. -/
theorem stop_constants (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd) :
    Stop.prefactor hd ε h hδ hM = p₀ ∧ Stop.budget hd ε h hδ hM = b₀ :=
  ⟨rfl, rfl⟩

private theorem stop_signs : 0 ≤ p₀ ∧ 0 < b₀ := by
  have hδ : D0.markLoss hd ≤ δcapSh hd := D0.markLoss_le_shiftedMarkCap hd
  have hM : M_sh hd = D0.stopSlope hd := max_eq_left (D0.shiftedSlope_le hd)
  exact ⟨Stop.prefactor_nn hd ε h hδ hM, Stop.budget_pos hd ε h hδ hM⟩

theorem alpha_pos : 0 < α₀ := by
  have hb := (stop_signs hd ε h).2
  have hχ := (D0.tolerance_pos hd ε h).1
  exact Real.sqrt_pos.mpr (by positivity)

/-- Cost after applying the one-dimensional square-sum estimate. -/
theorem alpha_payment :
    (2 * (1 - Real.exp (-s₀))⁻¹) ^ 2 * (α₀ ^ 2 * b₀) ≤ χ₀ / 128 := by
  have hb := (stop_signs hd ε h).2
  have hχ := (D0.tolerance_pos hd ε h).1
  unfold D0.Link.alpha
  rw [Real.sq_sqrt (by positivity), ← div_eq_mul_inv]
  set u := (2 / (1 - Real.exp (-s₀))) ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hdv : 0 < 128 * (1 + u) * (1 + b₀) := by positivity
  rw [← mul_assoc, ← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ hdv (by norm_num : (0:ℝ) < 128)).mpr
  nlinarith only [hχ, mul_pos hχ hb, mul_nonneg hχ.le hu]

/-- Direct charge before the square-sum estimate. -/
theorem alpha_square : α₀ ^ 2 * b₀ ≤ χ₀ / 128 := by
  have hb := (stop_signs hd ε h).2
  have hχ := (D0.tolerance_pos hd ε h).1
  unfold D0.Link.alpha
  rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
  set u := (2 / (1 - Real.exp (-s₀))) ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hdv : 0 < 128 * (1 + u) * (1 + b₀) := by positivity
  apply (div_le_div_iff₀ hdv (by norm_num : (0:ℝ) < 128)).mpr
  linarith only [hχ, mul_nonneg hχ.le hu, mul_nonneg (mul_nonneg hχ.le hu) hb.le]

/-- Numerical factor for one link at the chosen radius. -/
def linkB :=
  ((d : ℝ) - 1) * |D0.proj5 hd ε| + ((d : ℝ) - 1) * Real.exp t₀ * p₀ / α₀

theorem linkB_nn : 0 ≤ linkB hd ε h := by
  have hp := (stop_signs hd ε h).1
  have ha := alpha_pos hd ε h
  have hd' := sub_nonneg.mpr (show (1 : ℝ) ≤ d by exact_mod_cast (by omega : 1 ≤ d))
  unfold linkB
  positivity

include h in
theorem link_gap_lt : gapPrice hd ε R₀ < 1 := by
  unfold gapPrice D0.Link.gapRate
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff]
  linarith only [D0.small_pos hd h]

theorem tube_bounds : t₀ ≤ 1 / 2 ∧ s₀ ≤ 1 / 64 := by
  have hcap : t₀ ≤ 1 / (2 * (1 + |D0.forecastDeg hd ε|)) :=
    (D0.tube_le_forecastCap hd ε h).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he := D0.small_le_early hd h
  have hm : D0.early hd ε ≤ (1 - thetaW d * Real.sqrt d) / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hcap.trans ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith only [abs_nonneg (D0.forecastDeg hd ε)])
  · linarith only [he, hm, mul_nonneg (thetaW_pos hd).le (Real.sqrt_nonneg (d : ℝ))]

private theorem linkB_upper : linkB hd ε h ≤ D0.Link.mass hd ε h := by
  have hp := (stop_signs hd ε h).1
  have ha := alpha_pos hd ε h
  have hd' := sub_nonneg.mpr (show (1 : ℝ) ≤ d by exact_mod_cast (by omega : 1 ≤ d))
  have ht : t₀ ≤ 1 := by linarith only [(tube_bounds hd ε h).1]
  unfold linkB D0.Link.mass
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hd') hp) ha.le)

theorem degree_upper :
    degreePrice hd ε h (linkB hd ε h) ≤ D0.Link.degree hd ε h := by
  obtain ⟨ht, hsm⟩ := tube_bounds hd ε h
  have hs := optTilt_pos hd ε
  have hs1 := sub_pos.mpr (optTilt_lt_one hd ε h)
  have hb := linkB_nn hd ε h
  have hb' := linkB_upper hd ε h
  have hm := hb.trans hb'
  unfold degreePrice linkBase D0.Link.degree D0.namedG
  dsimp only
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb' hs.le) (sq_nonneg _))) (by positivity)
  · have h0 : t₀ + 2 * s₀ ≤ 1 := by linarith only [ht, hsm]
    have h1 := mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α := ℝ) (D0.namedG hd ε))
    unfold D0.namedG at h1
    linarith only [h1, ht]

private theorem total_upper :
    0 ≤ totalPrice hd ε h (linkB hd ε h) R₀ ∧
      totalPrice hd ε h (linkB hd ε h) R₀ ≤ D0.Link.total hd ε h := by
  have hpf := ETilt.pref_pos hd ε h
  have h₀ : 0 ≤ degreePrice hd ε h (linkB hd ε h) :=
    mul_nonneg (linkBase_nonneg hd ε h (linkB_nn hd ε h)) (Real.exp_pos _).le
  have hc := inv_pos.mpr (sub_pos.mpr (ETilt.rates hd ε h).1.1)
  have hg := inv_pos.mpr (sub_pos.mpr (link_gap_lt hd ε h))
  have hp : ETilt.pref hd ε h ≤ D0.forecastPref hd ε := by
    linarith only [hpf, ETilt.pref_le hd ε h]
  have hp' := hpf.trans_le hp
  unfold totalPrice
  refine ⟨by positivity, ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) (degree_upper hd ε h) h₀
      (mul_nonneg (by norm_num) hp'.le)) hc.le) hg.le

private theorem terminal_upper : terminalPrice hd ε h ≤ D0.Link.terminal hd ε h := by
  have ht : t₀ ≤ 1 := by linarith only [(tube_bounds hd ε h).1]
  have hn : n16ASumConst hd ε h ≤ D0.forecastN16 hd ε h := by
    have hδ : 0 < (D0.stops hd ε h).δW := by
      change 0 < D0.levelRate hd / 16
      exact div_pos (D0.levelRate_pos hd) (by norm_num)
    have hq := inv_pos.mpr (sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hδ))))
    unfold n16ASumConst D0.forecastN16 altAgyR2.statConst
    exact max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ht) hq.le)) le_rfl
  have hχ := (D0.tolerance_pos hd ε h).1
  have he := D0.envelope_pos hd ε h
  unfold terminalPrice D0.Link.terminal
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (by norm_num))

/-- Uniform series and terminal budgets for the U4 corrections. -/
theorem link_caps :
    t₀ * degreePrice hd ε h (linkB hd ε h) ≤ 1 / 2 ∧
    ((d : ℝ) - 1) * totalPrice hd ε h (linkB hd ε h) R₀ * t₀ * terminalPrice hd ε h ≤
      χ₀ / 64 := by
  have ht := D0.tube_pos hd ε h
  have hc := D0.tube_le_linkCap hd ε h
  have hd' := sub_nonneg.mpr (show (1 : ℝ) ≤ d by exact_mod_cast (by omega : 1 ≤ d))
  constructor
  · have hdg := (degree_upper hd ε h).trans (le_abs_self _)
    have hb : t₀ ≤ 1 / (2 * (1 + |D0.Link.degree hd ε h|)) := hc.trans (min_le_left _ _)
    have hem := (le_div_iff₀ (by positivity)).mp hb
    exact (mul_le_mul_of_nonneg_left hdg ht.le).trans (by linarith only [ht, hem])
  · obtain ⟨h₀, h₁⟩ := total_upper hd ε h
    have hm := (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hd') (terminal_upper hd ε h)
      (terminalPrice_nonneg hd ε h) (mul_nonneg hd' (h₀.trans h₁))).trans (le_abs_self _)
    have hb : t₀ ≤ χ₀ / (64 * (1 + |((d : ℝ) - 1) * D0.Link.total hd ε h *
        D0.Link.terminal hd ε h|)) := hc.trans (min_le_right _ _)
    have hem := (le_div_iff₀ (by positivity)).mp hb
    rw [mul_right_comm _ t₀]
    exact (mul_le_mul_of_nonneg_right hm ht.le).trans (by linarith only [ht, hem])

end CritFPTAS.CA1V2J.P16.P16K3.LinkSum
end

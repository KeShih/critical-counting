import CritFPTAS.CA1V2_P16K3_StopEntry
import CritFPTAS.CA1V2_P16_alt_agy_OptCount

/-! The gap and level tilts leave a strict margin after three late losses. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD
open altAgy altAgy.ShiftedN15 altAgyR2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "s₀" => (D0.small hd ε)

def tilt := 4 * s₀
local notation "μ₀" => (tilt hd ε)

def price := max (Real.exp (-μ₀)) (thetaR2 hd ε)
local notation "θ₀" => (price hd ε)

theorem price_pos : 0 < θ₀ := (Real.exp_pos _).trans_le (le_max_left _ _)

theorem two_tube_le : 2 * D0.tube hd ε h ≤ μ₀ := by
  unfold tilt
  linarith only [tube_le_small_div_16 hd ε h,D0.small_pos hd h]

theorem tube_le_half : D0.tube hd ε h ≤ μ₀ / 2 := by
  linarith only [two_tube_le hd ε h]

include h

theorem tilt_pos : 0 < μ₀ := mul_pos (by norm_num) (D0.small_pos hd h)

theorem tilt_le (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd) :
    μ₀ ≤ κ_sh_in hd := by
  have he : D0.early hd ε ≤ Real.log d / (64 * ConcreteCA1.L.CmT * (D0.stopSlope hd : ℝ)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hc : 8 * Real.log d ≤ 4 * Cg_sh hd := by
    have ha := Real.log_nonneg (by linarith : (1:ℝ) ≤ (d:ℝ)+1)
    have hb := Real.log_nonneg (by linarith : (1:ℝ) ≤ (d:ℝ)+2)
    unfold Cg_sh
    linarith only [ha,hb]
  have hr := hc.trans (four_Cg_le_M_sh_κ hd hδ)
  rw [hM] at hr
  have hm := D0.stopSlope_pos hd
  have hp := κ_sh_pos hd hδ
  have hu := (D0.small_le_early hd h).trans he
  norm_num [ConcreteCA1.L.CmT] at hu
  have hh := (le_div_iff₀ (by positivity)).mp hu
  unfold tilt κ_sh_in
  apply (mul_le_mul_iff_left₀ hm).mp
  nlinarith only [hr,hh,mul_pos hm hp]

theorem thetaR2_le_exp : thetaR2 hd ε ≤ Real.exp (-μ₀) := by
  have hs := D0.small_pos hd h
  have ht := thetaW_pos hd
  have hh := altNamed.small_le_quarter hd ε h
  have hr : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (by omega : 1 ≤ d)
  have ht' := le_mul_of_one_le_right ht.le hr
  have hθ : thetaW d ≤ Real.exp (-(5 * s₀)) := by
    exact le_trans (by linarith only [hh,ht',hs]) (Real.add_one_le_exp _)
  apply max_le
  · unfold altNamed.contPrice tilt
    refine (mul_le_mul_of_nonneg_right hθ (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  · have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have he : D0.early hd ε ≤ Real.log d / 64 := (min_le_left _ _).trans (min_le_right _ _)
    rw [show (d:ℝ)⁻¹ = Real.exp (-(Real.log d)) by rw [Real.exp_neg, Real.exp_log hd'],
      ← Real.exp_add,Real.exp_le_exp]
    unfold tilt
    linarith only [hs,he,D0.small_le_early hd h]

theorem price_eq : θ₀ = Real.exp (-μ₀) := max_eq_left (thetaR2_le_exp hd ε h)

theorem price_lt : θ₀ < 1 := by
  rw [price_eq hd ε h]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (tilt_pos hd ε h))

theorem price_exp : θ₀ * Real.exp (3 * s₀) < 1 := by
  rw [price_eq hd ε h,← Real.exp_add,Real.exp_lt_one_iff]
  unfold tilt
  linarith only [D0.small_pos hd h]

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end

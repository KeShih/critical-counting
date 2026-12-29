import CritFPTAS.CA1V2_P16K3_LinkPaid
import CritFPTAS.CA1V2_P16K3_ShortLinkMenu
import CritFPTAS.CA1V2_P16K3_ShortBudget

/-! Summation of the numerical errors at a short direction and its
preceding links, using the same marker as for the forecast family. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkSum
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K
open altAgy altAgy.W2 P16K.P3acx NormCX
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "s₀" => (D0.small hd ε)
local notation "t₀" => (D0.tube hd ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "R₀" => (D0.Link.gapRate hd ε)
local notation "δ₀" => (δK hd ε h)
local notation "F₀" => (V2CX.sites hd Q ε h p x w)
local notation "C₀" => (singleShortErrComps hd Q ε h p x w)
local notation "f₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x f₀ w η a)
local notation "M₀" => (Stop.marker hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α₀)


theorem marker_charge (hE : 0 ≤ E₀) :
    ∑ i, M₀ i ^ 2 ≤ χ₀ * E₀ / 128 := by
  have hc : 2 ≤ (2 * (1 - Real.exp (-s₀))⁻¹) ^ 2 := by
    have hu := one_le_inv₀ (show 0 < 1 - Real.exp (-s₀) from sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (D0.small_pos hd h))))
    have hv : 1 ≤ (1 - Real.exp (-s₀))⁻¹ :=
      hu.mpr (sub_le_self _ (Real.exp_pos _).le)
    have hv' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (le_mul_of_one_le_right (by norm_num) hv) 2
    exact le_trans (by norm_num) hv'
  have hb := joint_marker_bound hd Q ε h p x w η a hE _ (sq_nonneg _) (alpha_payment hd ε h)
  have hh := mul_le_mul_of_nonneg_right hc (sum_nonneg
    (s := Finset.univ) fun i _ => sq_nonneg (M₀ i))
  linarith only [hh, hb]

theorem single_short_prices (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (ht : (L₀).block.g + 1 < x.t) :
    ∃ U : Site' x → ℝ, (∀ i, 0 ≤ U i) ∧
      (∑ i, U i) + (∑ c ∈ C₀, Real.log (1 + Split.discounted F₀
        (atRadius hd Q ε h p x w η a) δ₀ U c)) ≤ χ₀ * E₀ / 64 := by
  have hf := Stop.jointUnits_nonneg hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
  have hE : 0 ≤ E₀ :=
    zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ A => hf b A _)
      (obstacle_ge hd ε) w η a)
  have hM := Stop.marker_pos hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α₀
    (alpha_pos hd ε h)
  have hmark := marker_charge hd Q ε h p x w η a hE
  have hsq := (spread_sq x s₀ M₀ (D0.small_pos hd h) (fun i => (hM i).le)).trans
    (joint_marker_bound hd Q ε h p x w η a hE _ (sq_nonneg _) (alpha_payment hd ε h))
  have hd' := sub_nonneg.mpr (show (1 : ℝ) ≤ d by exact_mod_cast (by omega : 1 ≤ d))
  have hp : 0 ≤ D0.Link.prefactor hd ε h := by
    rw [← (stop_constants hd ε h (shifted_mark hd) (shifted_slope hd)).1]
    exact Stop.prefactor_nn hd ε h (shifted_mark hd) (shifted_slope hd)
  have hb₁ := div_nonneg
    (mul_nonneg (mul_nonneg hd' (Real.exp_pos t₀).le) hp) (alpha_pos hd ε h).le
  have hbr := x.P.sdl_bareLive_of_live w hw
  have hu := (link_caps hd ε h).1
  have hprice := ShortForm.err_budget hd ε h (D0.tube_le_shortErrCap hd ε h)
  refine ShortForm.err_log hd Q ε h p x w η a hx ht hw hs M₀ hM hE
    (Stop.static_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a)
    (Stop.units_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a)
    hmark hsq (mul_nonneg hd' (abs_nonneg (D0.proj5 hd ε))) hb₁
    (Stop.price_pos hd ε).le ?_ (link_gap_lt hd ε h) hu hprice ?_
  · simp only [Stop.price_eq hd ε h, Stop.tilt, D0.Link.gapRate, neg_mul, le_refl]
  · intro y hi hsp hd' hfp ho hn z hfit j htm hgap i
    rw [← (stop_constants hd ε h (shifted_mark hd) (shifted_slope hd)).1]
    exact ShortForm.link_menu_le hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α₀
      (alpha_pos hd ε h) hbr hs hx.1 hi hsp hd' hfp ho hn hfit htm y.2.recd hgap i

end CritFPTAS.CA1V2J.P16.P16K3.LinkSum

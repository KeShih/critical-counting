import CritFPTAS.CA1V2_P16K3_LinkBudget
import CritFPTAS.CA1V2_P16K3_LinkBill
import CritFPTAS.CA1V2_P16K3_LinkMenu
import CritFPTAS.CA1V2_P16K3_JointUnits

/-! Apply the link estimates at their common score and pre-input scale. -/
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
local notation "C₀" => (u4EOptComps hd Q ε h p x w)
local notation "f₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x f₀ w η a)
local notation "M₀" => (Stop.marker hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α₀)

theorem joint_marker_bound (hE : 0 ≤ E₀) (K : ℝ) (hK : 0 ≤ K)
    (hb : K * (α₀ ^ 2 * D0.Link.budget hd ε h) ≤ χ₀ / 128) :
    K * ∑ i, M₀ i ^ 2 ≤ χ₀ * E₀ / 64 := by
  have ha := Stop.marker_sq hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α₀ a
  rw [(stop_constants hd ε h (shifted_mark hd) (shifted_slope hd)).2] at ha
  refine (mul_le_mul_of_nonneg_left ha hK).trans ?_
  rw [← mul_assoc]
  have hn := Stop.stop_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a
  have hp : 0 < D0.Link.budget hd ε h := by
    rw [← (stop_constants hd ε h (shifted_mark hd) (shifted_slope hd)).2]
    exact Stop.budget_pos hd ε h (shifted_mark hd) (shifted_slope hd)
  have h0 := mul_nonneg hK (mul_nonneg (sq_nonneg α₀) hp.le)
  exact (mul_le_mul_of_nonneg_left hn h0).trans
    ((mul_le_mul_of_nonneg_right hb (mul_nonneg (by norm_num) hE)).trans_eq (by ring))

theorem u4E_prices (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (ht : (L₀).block.g + 1 < x.t) :
    ∃ U : Site' x → ℝ, (∀ i, 0 ≤ U i) ∧
      (∑ i, U i) + (∑ c ∈ C₀, Real.log (1 + Split.discounted F₀
        (atRadius hd Q ε h p x w η a) δ₀ U c)) ≤ χ₀ * E₀ / 32 := by
  have hf := Stop.jointUnits_nonneg hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
  have hE : 0 ≤ E₀ :=
    zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ A => hf b A _)
      (obstacle_ge hd ε) w η a)
  have hM := Stop.marker_pos hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α₀
    (alpha_pos hd ε h)
  have hmark := joint_marker_bound hd Q ε h p x w η a hE 1 zero_le_one
    (by rw [one_mul]; exact alpha_square hd ε h)
  rw [one_mul] at hmark
  have hsq := (spread_sq x s₀ M₀ (D0.small_pos hd h) (fun i => (hM i).le)).trans
    (joint_marker_bound hd Q ε h p x w η a hE _ (sq_nonneg _) (alpha_payment hd ε h))
  have hd' := sub_nonneg.mpr (show (1 : ℝ) ≤ d by exact_mod_cast (by omega : 1 ≤ d))
  have hp : 0 ≤ D0.Link.prefactor hd ε h := by
    rw [← (stop_constants hd ε h (shifted_mark hd) (shifted_slope hd)).1]
    exact Stop.prefactor_nn hd ε h (shifted_mark hd) (shifted_slope hd)
  have hb₁ := div_nonneg
    (mul_nonneg (mul_nonneg hd' (Real.exp_pos t₀).le) hp) (alpha_pos hd ε h).le
  have hbr := x.P.sdl_bareLive_of_live w hw
  obtain ⟨hu,hprice⟩ := link_caps hd ε h
  refine LinkForm.log_bound hd Q ε h p x w η a hx hw hbr ht M₀ hM hE
    (Stop.static_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a)
    hmark hsq (mul_nonneg hd' (abs_nonneg (D0.proj5 hd ε))) hb₁
    (Stop.price_pos hd ε).le ?_ (link_gap_lt hd ε h) hu hprice ?_
  · simp only [Stop.price_eq hd ε h, Stop.tilt, D0.Link.gapRate, neg_mul, le_refl]
  · intro y hi hsp hd' ho hn z hfit j htm hgap i
    rw [← (stop_constants hd ε h (shifted_mark hd) (shifted_slope hd)).1]
    exact LinkForm.link_menu_le hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α₀
      (alpha_pos hd ε h) hbr hs hx.1 hi hsp hd' ho hn hfit htm y.2.recd hgap i

end CritFPTAS.CA1V2J.P16.P16K3.LinkSum

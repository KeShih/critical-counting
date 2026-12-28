import CritFPTAS.CA1V2_P16K3_ReqStopFibre
import CritFPTAS.CA1V2_P16K3_LinkBudget
import CritFPTAS.CA1V2_P16K3_LinkSpread

/-! The D0 choice of scale makes the required U4 discounts and their issue
markers affordable at the same score as the optional gas. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqStop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx SC.Words
open private CritFPTAS.CA1V2J.P16.P16K3.LinkSum.linkB_upper from CritFPTAS.CA1V2_P16K3_LinkBudget
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "s₀" => (D0.small hd ε)
local notation "H₀" => (charge hd Q ε h p x w η α₀)
local notation "M₀" => (mark hd Q ε h p x w η α₀)
local notation "B₀" => (activity hd Q ε h p x w η α₀)
local notation "T₀" => (tag hd Q ε h p x w η H₀)
local notation "f₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x f₀ w η a)
local notation "S₀" => (LinkSum.spread x s₀ M₀)

theorem menuRate_eq : menuRate hd ε h α₀ = LinkSum.linkB hd ε h := by
  rw [menuRate, rate, (LinkSum.stop_constants hd ε h (shifted_mark hd) (shifted_slope hd)).1]
  rfl

theorem menuRate_le : menuRate hd ε h α₀ ≤ D0.Link.mass hd ε h :=
  (menuRate_eq hd ε h).trans_le (CritFPTAS.CA1V2J.P16.P16K3.LinkSum.linkB_upper hd ε h)

private theorem score_nn : 0 ≤ E₀ := by
  have hf := Stop.jointUnits_nonneg hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
  exact zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ A => hf b A _)
    (obstacle_ge hd ε) w η a)

private theorem weighted (hE : 0 ≤ E₀) (K : ℝ) (hK : 0 ≤ K)
    (hb : K * (α₀ ^ 2 * D0.Link.budget hd ε h) ≤ χ₀ / 128) :
    K * ∑ j, M₀ j ^ 2 ≤ χ₀ * E₀ / 64 := by
  have hm := Stop.marker_sq hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α₀ a
  have hc := LinkSum.stop_constants hd ε h (shifted_mark hd) (shifted_slope hd)
  have hs := Stop.stop_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a
  have hn := (Stop.budget_pos hd ε h (shifted_mark hd) (shifted_slope hd)).le
  rw [hc.2] at hm hn
  have he := hm.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg _) hn))
  refine (mul_le_mul_of_nonneg_left he hK).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (mul_nonneg (by norm_num) hE)).trans_eq (by ring)

theorem mark_paid : ∑ i, M₀ i ^ 2 ≤ χ₀ * E₀ / 64 := by
  have hs := weighted hd Q ε h p x w η a
    (score_nn hd Q ε h p x w η a) 1 zero_le_one (by rw [one_mul]; exact LinkSum.alpha_square hd ε h)
  rw [one_mul] at hs
  exact hs

theorem charge_paid : ∑ i, H₀ i ≤ χ₀ * E₀ / 64 :=
  (charge_le hd Q ε h p x w η α₀).trans (mark_paid hd Q ε h p x w η a)

theorem activity_paid : ∑ i, B₀ i ^ 2 ≤ χ₀ * E₀ / 64 :=
  (activity_sq hd Q ε h p x w η α₀ (LinkSum.alpha_pos hd ε h)).trans
    (mark_paid hd Q ε h p x w η a)

theorem spread_paid : ∑ j, S₀ j ^ 2 ≤ χ₀ * E₀ / 64 :=
  (LinkSum.spread_sq x s₀ M₀ (D0.small_pos hd h)
    (fun i => (mark_pos hd Q ε h p x w η α₀ (LinkSum.alpha_pos hd ε h) i).le)).trans
    (weighted hd Q ε h p x w η a (score_nn hd Q ε h p x w η a)
      _ (sq_nonneg _) (LinkSum.alpha_payment hd ε h))

variable {ι X : Type} [Fintype ι]

theorem by_gap (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (s : Finset X) (code : X → ι → CTerm) (J : X → ι → IRec2 d)
    (j : ι → Fin x.t) (g : ι → ℕ) (S : ι → Finset ℕ)
    (hi : Set.InjOn code (s : Set X))
    (hm : ∀ y ∈ s, ∀ i, code y i ∈ menu (g i) (S i))
    (hgap : ∀ y ∈ s, ∀ i, D5.stopGap (J y i).base (j i).val = g i)
    (hg : ∀ i, 1 ≤ g i ∧ g i ≤ x.t + 1) :
    (∑ y ∈ s, ∏ i, T₀ (J y i) (j i) (code y i)) ≤
      LinkSum.linkB hd ε h ^ Fintype.card ι * Stop.price hd ε ^ (∑ i, g i) := by
  have hsum := fibre hd Q ε h p x w η α₀ (LinkSum.alpha_pos hd ε h) hw hs s code J j g S
    hi hm hgap hg one_pos (Or.inl le_rfl)
  rwa [one_mul, prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum,
    menuRate_eq hd ε h] at hsum

/-- For a stretch with a genuine correction one retains the marker spread
at its terminal time. This uses exactly the same gap rate as the optional sum. -/
theorem by_issue (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (s : Finset X) (code : X → ι → CTerm) (J : X → ι → IRec2 d)
    (j : ι → Fin x.t) (g : ι → ℕ) (S : ι → Finset ℕ)
    (hi : Set.InjOn code (s : Set X))
    (hm : ∀ y ∈ s, ∀ i, code y i ∈ menu (g i) (S i))
    (hgap : ∀ y ∈ s, ∀ i, D5.stopGap (J y i).base (j i).val = g i)
    (hg : ∀ i, 1 ≤ g i ∧ g i ≤ x.t + 1) (k : Fin x.t)
    (hk : ∀ i, j i ≤ k ∧ k.val - (j i).val ≤ ∑ i, g i)
    (hb : ∀ y ∈ s, ∃ i, code y i ≠ .static) :
    (∑ y ∈ s, ∏ i, T₀ (J y i) (j i) (code y i)) ≤
      S₀ k * (LinkSum.linkB hd ε h ^ Fintype.card ι *
        D0.Link.gapRate hd ε ^ (∑ i, g i)) := by
  have hp := mark_pos hd Q ε h p x w η α₀ (LinkSum.alpha_pos hd ε h)
  have hu := LinkSum.spread_pos x s₀ M₀ (D0.small_pos hd h).le hp k
  have hx (i : ι) : M₀ (j i).castSucc ≤ Real.exp (s₀ * (∑ i, g i : ℕ)) * S₀ k :=
    LinkSum.spread_ge x s₀ M₀ (D0.small_pos hd h).le (fun i => (hp i).le)
      k (j i) (hk i).1 (hk i).2
  refine (fibre hd Q ε h p x w η α₀ (LinkSum.alpha_pos hd ε h) hw hs s code J j g S
    hi hm hgap hg (mul_pos (Real.exp_pos _) hu) (Or.inr ⟨hx,hb⟩)).trans_eq ?_
  have he : Real.exp (s₀ * (∑ i, g i : ℕ)) = Real.exp s₀ ^ (∑ i, g i) := by
    rw [mul_comm, Real.exp_nat_mul]
  have hθ : Stop.price hd ε = Real.exp (-4 * s₀) := by
    rw [Stop.price_eq hd ε h, Stop.tilt, neg_mul]
  rw [prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum, he,
    menuRate_eq hd ε h, hθ, D0.Link.gapRate, mul_pow]
  ring

end CritFPTAS.CA1V2J.P16.P16K3.ReqStop

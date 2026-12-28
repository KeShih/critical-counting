import CritFPTAS.CA1V2_P16K3_ETilt
import CritFPTAS.CA1V2_P16K3_Norm_cx
import CritFPTAS.CA1V2_P16_alt_agy_OptShort

/-! The tilted N16E estimate contributes at most χ/400 of the enlarged score
to the logarithmic optional error, for every nonnegative site discount. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K
open scoped Classical
open altAgy altAgy.W2 P16K.P3acx

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "δ₀" => (δK hd ε h)
local notation "ρ₀" => (D0.tube hd ε h)
local notation "τ₀" => (D0.tolerance hd ε h)

/-- Discounting can only decrease the error on any subfamily. -/
theorem discounted_log_sum_le {ι γ : Type} (F : γ → Finset ι) (R : γ → ℝ)
    (hr : ∀ c, 0 ≤ R c) (δ : ℝ) (H : ι → ℝ) (hH : ∀ i, 0 ≤ H i) (S : Finset γ) :
    ∑ c ∈ S, Real.log (1 + Split.discounted F R δ H c) ≤
      ∑ c ∈ S, Real.exp (δ * (F c).card) * R c := by
  refine sum_le_sum fun c _ => ?_
  have hR := hr c
  have hn := Split.discounted_nn F R δ hr H c
  refine (Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos hn)).trans ?_
  rw [add_comm, add_sub_cancel_right]
  exact mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun i _ => hH i)))

theorem n16E_error_of_caps
    (hTube : ρ₀ * ETilt.base hd ε h ≤ 1 / 2)
    (hprice : 4 * (ETilt.price hd ε h * ρ₀) ≤ (τ₀).χ / 400)
    (p : Par) (x : Instc d) (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t)
    (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (f : Predict.Units hd Q ε h p x)
    (hs : scoreE hd Q ε h p x w η a ≤ 4 * scoreEOf hd Q ε h p x f w η a)
    (H : Site' x → ℝ) (hH : ∀ i, 0 ≤ H i) :
    ∑ c ∈ n16EOptComps hd Q ε h p x w,
      Real.log (1 + Split.discounted (V2CX.sites hd Q ε h p x w)
        (atRadius hd Q ε h p x w η a) δ₀ H c) ≤
      (τ₀).χ * scoreEOf hd Q ε h p x f w η a / 400 := by
  have hδ : δ₀ ≤ 2 * D0.small hd ε :=
    le_trans (min_le_right _ _) (by linarith only [D0.small_pos hd h])
  let u : U3 := fun _ => (ρ₀ : ℂ)
  have hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu := by
    intro i
    change ‖(ρ₀ : ℂ)‖ ≤ ρ₀
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D0.tube_pos hd ε h)]
  have hz : ‖(Real.exp (L₀).K.ν : ℂ)‖ ≤ Real.exp (L₀).K.ν := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hr (γ : CutOptComp hd Q ε h p x w) :
      atRadius hd Q ε h p x w η a γ =
        ‖cutOptW hd Q ε h p x w η a u (Real.exp (L₀).K.ν : ℂ) 0 (firstOrder Q x.t) γ‖ := by
    rw [component_factor hd Q ε h p x w γ η a u (Real.exp (L₀).K.ν : ℂ) 0 (firstOrder Q x.t),
      norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), atRadius]
    unfold mon altAgy.degTotal u
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, pow_add, pow_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D0.tube_pos hd ε h)]
  refine (discounted_log_sum_le _ _ (fun c => by rw [hr c]; exact norm_nonneg _) _ H hH _).trans ?_
  simp_rw [hr]
  refine (ETilt.weighted_sum hd Q ε h δ₀ hδ hTube p x hx ht w hw η a hu hz 0
    (firstOrder Q x.t)).trans ?_
  have hn : 0 ≤ scoreEOf hd Q ε h p x f w η a := by
    exact nonneg_of_mul_nonneg_right ((P4R.scoreE_nonneg hd Q ε h p x w η a).trans hs)
      (by norm_num : (0 : ℝ) < 4)
  refine (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (ETilt.price_nn hd ε h) (D0.tube_pos hd ε h).le)).trans ?_
  rw [← mul_assoc, mul_comm _ 4, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hprice hn

/-- Exact decomposition of the error over the four remaining classes. -/
theorem errorLog_partition (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (H : Site' x → ℝ) :
    let r := fun c => Real.log (1 + Split.discounted (V2CX.sites hd Q ε h p x w)
        (atRadius hd Q ε h p x w η a) δ₀ H c)
    errorLog hd Q ε h p x w η a H =
      (∑ c ∈ n16EOptComps hd Q ε h p x w, r c) +
      (∑ c ∈ u4EOptComps hd Q ε h p x w, r c) +
      (∑ c ∈ singleShortOptComps hd Q ε h p x w, r c) +
      (∑ c ∈ multiOptComps hd Q ε h p x w, r c) := by
  let r := fun c => Real.log (1 + Split.discounted (V2CX.sites hd Q ε h p x w)
        (atRadius hd Q ε h p x w η a) δ₀ H c)
  have hp := optComp_sum_partition hd Q ε h p x w r
  rw [← sum_sdiff (subset_univ (predOptComps hd Q ε h p x w)),
    shortOrMulti_partition] at hp
  dsimp only
  unfold errorLog
  unfold r at hp
  linarith only [hp]

/-- Increasing the site discount decreases every logarithmic bucket. -/
theorem discounted_log_antitone {ι γ : Type} (F : γ → Finset ι) (R : γ → ℝ)
    (hr : ∀ c, 0 ≤ R c) (δ : ℝ) (H K : ι → ℝ) (hHK : ∀ i, H i ≤ K i) (S : Finset γ) :
    ∑ c ∈ S, Real.log (1 + Split.discounted F R δ K c) ≤
      ∑ c ∈ S, Real.log (1 + Split.discounted F R δ H c) := by
  refine sum_le_sum fun c _ => Real.log_le_log
    (add_pos_of_pos_of_nonneg one_pos (Split.discounted_nn F R δ hr K c))
    (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (sum_le_sum fun i _ => hHK i)))
    (mul_nonneg (Real.exp_pos _).le (hr c))

private theorem sum_costs {b r u t m n u₀ t₀ m₀ u₁ t₁ m₁ s : ℝ}
    (hpred : r ≤ b / 128) (hu : u + u₀ ≤ b / 32)
    (ht : t + t₀ ≤ b / 32) (hm : m + m₀ ≤ b / 32)
    (hu' : u₁ ≤ u₀) (ht' : t₁ ≤ t₀) (hm' : m₁ ≤ m₀)
    (hn : n ≤ b / 400) (hs : s = u + t + m) (hb : 0 ≤ b) :
    r + s + (n + u₁ + t₁ + m₁) ≤ b / 8 := by
  linarith

/-- Each of the three remaining classes may choose its own discount.
Their sum is the common discount for the gas. -/
theorem optionalPrices_of_buckets
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (f : Predict.Units hd Q ε h p x)
    (hTube : ρ₀ * ETilt.base hd ε h ≤ 1 / 2)
    (hprice : 4 * (ETilt.price hd ε h * ρ₀) ≤ (τ₀).χ / 400)
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g + 1 < x.t)
    (hw : x.P.live w) (hs : scoreE hd Q ε h p x w η a ≤ 4 * (scoreEOf hd Q ε h p x f w η a))
    (hpred : SCCube.b20C δ₀ * predictableSq hd Q ε h p x w η a ≤ (τ₀).χ * (scoreEOf hd Q ε h p x f w η a) / 128)
    (hu4 : ∃ U : Site' x → ℝ, (∀ i, 0 ≤ U i) ∧
      (∑ i, U i) + (∑ c ∈ u4EOptComps hd Q ε h p x w,
        Real.log (1 + Split.discounted (V2CX.sites hd Q ε h p x w) (atRadius hd Q ε h p x w η a) δ₀ U c)) ≤ (τ₀).χ * (scoreEOf hd Q ε h p x f w η a) / 32)
    (hshort : ∃ T : Site' x → ℝ, (∀ i, 0 ≤ T i) ∧
      (∑ i, T i) + (∑ c ∈ singleShortOptComps hd Q ε h p x w,
        Real.log (1 + Split.discounted (V2CX.sites hd Q ε h p x w) (atRadius hd Q ε h p x w η a) δ₀ T c)) ≤ (τ₀).χ * (scoreEOf hd Q ε h p x f w η a) / 32)
    (hmulti : ∃ M : Site' x → ℝ, (∀ i, 0 ≤ M i) ∧
      (∑ i, M i) + (∑ c ∈ multiOptComps hd Q ε h p x w,
        Real.log (1 + Split.discounted (V2CX.sites hd Q ε h p x w) (atRadius hd Q ε h p x w η a) δ₀ M c)) ≤ (τ₀).χ * (scoreEOf hd Q ε h p x f w η a) / 32) :
    OptionalPrices hd Q ε h p x f w η a := by
  obtain ⟨U,hU,hU4⟩ := hu4
  obtain ⟨T,hT,hT4⟩ := hshort
  obtain ⟨M,hM,hM4⟩ := hmulti
  let H := fun i => U i + T i + M i
  have hH (i : Site' x) : 0 ≤ H i := add_nonneg (add_nonneg (hU i) (hT i)) (hM i)
  have hR (c : CutOptComp hd Q ε h p x w) : 0 ≤ (atRadius hd Q ε h p x w η a) c := by
    have := D0.tube_pos hd ε h
    unfold atRadius
    positivity
  have h1 := discounted_log_antitone (V2CX.sites hd Q ε h p x w) (atRadius hd Q ε h p x w η a) hR δ₀ U H
    (fun i => by unfold H; linarith only [hT i, hM i]) (u4EOptComps hd Q ε h p x w)
  have h2 := discounted_log_antitone (V2CX.sites hd Q ε h p x w) (atRadius hd Q ε h p x w η a) hR δ₀ T H
    (fun i => by unfold H; linarith only [hU i, hM i]) (singleShortOptComps hd Q ε h p x w)
  have h3 := discounted_log_antitone (V2CX.sites hd Q ε h p x w) (atRadius hd Q ε h p x w η a) hR δ₀ M H
    (fun i => by unfold H; linarith only [hU i, hT i]) (multiOptComps hd Q ε h p x w)
  have h4 := n16E_error_of_caps hd Q ε h hTube hprice p x hx ht w hw η a f hs H hH
  have h5 : (∑ i, H i) = (∑ i, U i) + (∑ i, T i) + ∑ i, M i := by
    simp only [H, sum_add_distrib]
  have hE : 0 ≤ (scoreEOf hd Q ε h p x f w η a) := nonneg_of_mul_nonneg_right
    ((P4R.scoreE_nonneg hd Q ε h p x w η a).trans hs) (by norm_num : (0 : ℝ) < 4)
  have h6 : 0 ≤ (τ₀).χ * (scoreEOf hd Q ε h p x f w η a) := mul_nonneg (D0.tolerance_pos hd ε h).1.le hE
  refine ⟨H, hH, ?_⟩
  rw [errorLog_partition]
  exact sum_costs hpred hU4 hT4 hM4 h1 h2 h3 h4 h5 h6


end CritFPTAS.CA1V2J.P16.P16K3.NormCX
end

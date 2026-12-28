import CritFPTAS.CA1V2_P16_alt_agy_OptShortL1Geom
import CritFPTAS.CA1V2_P16K_P3a_cx

/-! The gap series with the cost of the shifted loop already included. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P16
open CritFPTAS.CA1V2J.P16.P16K
open P3acx

set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option autoImplicit false


/-- Group by issuing pivot, degree, continuation, gap and switch distance.
The gap factor absorbs the cost of summing all issuing pivots. -/
theorem shFiveSeries {n : ℕ} (K L G H : ℕ) (C r l g a e Z : ℝ) (v : Fin n → ℕ → ℝ)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hl : 0 ≤ l) (hg : 0 ≤ g) (hZ : 0 ≤ Z)
    (hv : ∀ i : ℕ, ∑ j, v j i ≤ e ^ i * Z)
    {A B D F : ℝ}
    (hK : ∑ k ∈ range K, (if 2 ≤ k then r ^ k else 0) ≤ A)
    (hL : ∑ k ∈ range L, l ^ k ≤ B)
    (hG : ∑ k ∈ range G, (g*e) ^ k ≤ D)
    (hH : ∑ k ∈ range H, Real.exp (-a) ^ k ≤ F)
    (he : 0 ≤ e) :
    (∑ j, ∑ k ∈ range K, ∑ b ∈ range L, ∑ i ∈ range G, ∑ t ∈ range H,
      if 2 ≤ k then C * r ^ k * l ^ b * g ^ i * Real.exp (-(a * (t : ℝ))) * v j i else 0)
      ≤ C * A * B * D * F * Z := by
  have hK0 : 0 ≤ ∑ k ∈ range K, (if 2 ≤ k then r ^ k else 0) :=
    sum_nonneg fun k _ => by split_ifs <;> positivity
  have hL0 : 0 ≤ ∑ k ∈ range L, l ^ k := by positivity
  have hG0 : 0 ≤ ∑ k ∈ range G, (g*e) ^ k := by positivity
  have hH0 : 0 ≤ ∑ k ∈ range H, Real.exp (-a) ^ k := by positivity
  have hprod := mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hK hC) hL hL0
      (mul_nonneg hC (hK0.trans hK))) hG hG0
      (mul_nonneg (mul_nonneg hC (hK0.trans hK)) (hL0.trans hL))) hH hH0
      (mul_nonneg (mul_nonneg (mul_nonneg hC (hK0.trans hK)) (hL0.trans hL))
        (hG0.trans hG))) hZ
  refine le_trans ?_ hprod
  rw [sum_comm, Finset.mul_sum (s := range K), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm, Finset.mul_sum (s := range L), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm, Finset.mul_sum (s := range G), Finset.sum_mul, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm, Finset.mul_sum (s := range H), Finset.sum_mul]
  refine sum_le_sum fun t _ => ?_
  by_cases hk : 2 ≤ k
  · simp only [if_pos hk, ← Finset.mul_sum, mul_pow, ← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_left (hv i) (by positivity)).trans (le_of_eq ?_)
    rw [show -(a * (t : ℝ)) = (t : ℝ) * (-a) by ring]
    ring
  · simp only [if_neg hk, sum_const_zero, mul_zero, zero_mul]; exact le_rfl

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

include h in
lemma shGapRatio_lt {δ : ℝ} (hδ : δ ≤ D0.small hd ε) :
    optGRate hd ε * Real.exp δ * Real.exp (6 * shLoss d) < 1 := by
  have he : D0.early hd ε ≤ Real.log d / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hs := D0.small_le_early hd h
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold optGRate shLoss
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add, inv_mul_eq_div, div_lt_one hd0]
  exact (Real.exp_lt_exp.mpr (show 2 * D0.early hd ε + (δ + 6 * (Real.log d / 64)) < Real.log d by
    linarith only [he, hs, hl, hδ])).trans_eq (Real.exp_log hd0)

theorem shAtRadius_eq (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (γ : CutOptComp hd Q ε h p x w) :
    atRadius hd Q ε h p x w η a γ =
    ‖cutOptW hd Q ε h p x w η a (fun _ => (D0.tube hd ε h : ℂ))
      (Real.exp (L₀).K.ν : ℂ) 0 (firstOrder Q x.t) γ‖ := by
  have ht := D0.tube_pos hd ε h
  have hm (k : A3) : ‖mon k (fun _ => (D0.tube hd ε h : ℂ))‖ =
      D0.tube hd ε h ^ degTotal k := by
    rw [mon, degTotal, pow_add, pow_add, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  unfold atRadius
  rw [component_factor hd Q ε h p x w γ η a (fun _ => (D0.tube hd ε h : ℂ))
    (Real.exp (L₀).K.ν : ℂ) 0 (firstOrder Q x.t), norm_mul, norm_mul, norm_pow, hm,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]


/-- The discounted logarithmic contribution to OptionalPrices is bounded
by the static mass with the larger, input-independent support rate. -/
theorem shLogPrice_le (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (H : Site' x → ℝ) (hH : ∀ i, 0 ≤ H i) (γ : CutOptComp hd Q ε h p x w) :
    Real.log (1 + Real.exp (-(∑ i ∈ footprint' L₀ x γ.1.1.2, H i)) *
       (Real.exp (δK hd ε h * ((footprint' L₀ x γ.1.1.2).card : ℝ)) *
         atRadius hd Q ε h p x w η a γ)) ≤
    ‖cutOptW hd Q ε h p x w η a (fun _ => (D0.tube hd ε h : ℂ))
      (Real.exp (L₀).K.ν : ℂ) 0 (firstOrder Q x.t) γ‖ *
    Real.exp (D0.small hd ε * ((footprint' L₀ x γ.1.1.2).card : ℝ)) := by
  rw [shAtRadius_eq]
  have hsum := sum_nonneg (s := footprint' L₀ x γ.1.1.2) (fun i _ => hH i)
  have hdisc := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum)
  have hdK : δK hd ε h ≤ D0.small hd ε := D0.etaE_le_small hd ε h (D0.tolerance hd ε h)
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [add_sub_cancel_left, mul_comm _ (Real.exp (D0.small hd ε * _))]
  exact (mul_le_of_le_one_left (by positivity) hdisc).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdK (Nat.cast_nonneg _))) (norm_nonneg _))

end CritFPTAS.CA1V2J.P16.altAgy

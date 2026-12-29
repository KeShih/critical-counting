import CritFPTAS.CA1V2_P16K3_LinkDiscount

/-! A common pointwise price can be pulled out of a fibre after summing
the choices at each link. The negative gap tilt is paid from the padded span. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkSum
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem tilt_repay {a δ P G L : ℝ} (ha : 0 ≤ a) (hδ : δ ≤ a)
    (hL : 0 ≤ L) (hP : L ≤ P) (hG : G ≤ P) (U : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    Real.exp (-U) * Real.exp (δ * L) * N ≤
      Real.exp (2 * a * P) * (Real.exp (-(a * G)) * (Real.exp (-U) * N)) := by
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hN
  linarith only [mul_le_mul_of_nonneg_right hδ hL, mul_le_mul_of_nonneg_left hP ha,
    mul_le_mul_of_nonneg_left hG ha]

theorem discount_fibre {I J L X : Type} [Fintype I] [DecidableEq I]
    [DecidableEq J] [DecidableEq L]
    (s : Finset X) (code : X → I → L) (base : L) (extra : I → Finset L)
    (W : I → L → ℝ) (g : I → ℕ) (N : X → ℝ)
    {A P T B₀ B₁ Y r : ℝ} (hA : 0 < A) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hB₁ : 0 ≤ B₁) (hY : 0 ≤ Y)
    (f : I → J) (hf : Function.Injective f) (M : J → ℝ) (S : X → Finset J)
    (hc : ∀ x ∈ s, ∀ i, f i ∈ S x) (ha : ∀ i, M (f i) ≤ Real.exp r * A ∨ 1 ≤ Real.exp r * A)
    (hn : ∀ i c, 0 ≤ W i c) (he : ∀ i, base ∉ extra i)
    (hp : ∀ i, W i base ≤ B₀ * Y ^ g i)
    (hs : ∀ i, ∑ c ∈ extra i, W i c ≤ M (f i) * (B₁ * Y ^ g i))
    (hi : Set.InjOn code (s : Set X))
    (hm : ∀ x ∈ s, ∀ i, code x i ∈ insert base (extra i))
    (hb : ∀ x ∈ s, ∃ i, code x i ≠ base)
    (hraw : ∀ x ∈ s, N x ≤ P * T * ∏ i, W i (code x i)) :
    (∑ x ∈ s, Real.exp (-r) * (Real.exp (-(∑ j ∈ S x, charge (M j))) * N x)) ≤
      P * (∏ i, (B₀ + B₁) * Y ^ g i) * (T * A) := by
  have h1 := discount_menus s code base extra W (fun i => B₁ * Y ^ g i)
    (mul_pos (Real.exp_pos r) hA) f hf M S hc ha hn
    (fun i => mul_nonneg hB₁ (pow_nonneg hY _)) he hs hi hm hb
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun i _ => add_nonneg (hn i _) (mul_nonneg hB₁ (pow_nonneg hY _)))
      (fun i _ => show W i base + B₁ * Y ^ g i ≤ (B₀ + B₁) * Y ^ g i by
        rw [add_mul]
        exact add_le_add (hp i) le_rfl))
    (mul_pos (Real.exp_pos r) hA).le)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h2
    (mul_nonneg (Real.exp_pos (-r)).le (mul_nonneg hP hT))).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hraw x hx) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
    ring
  · rw [Real.exp_neg]
    field_simp
end CritFPTAS.CA1V2J.P16.P16K3.LinkSum

import CritFPTAS.CA1V2_P16K3_LinkSum

/-! Pay one logarithm per issuing position on the actual support, even when
the menu contains arbitrarily many levels for one link. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkSum
open Finset
set_option autoImplicit false
set_option maxHeartbeats 350000

def charge (v : ℝ) := Real.log (max 1 v)

theorem charge_nn (v : ℝ) : 0 ≤ charge v :=
  Real.log_nonneg (le_max_left _ _)

theorem charge_le (v : ℝ) : charge v ≤ v ^ 2 := by
  unfold charge
  rcases le_total v 1 with h | h
  · rw [max_eq_left h, Real.log_one]
    exact sq_nonneg v
  · rw [max_eq_right h]
    exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h)).trans (by nlinarith)

theorem charge_sum {J : Type} [Fintype J] (M : J → ℝ) :
    (∑ j, charge (M j)) ≤ ∑ j, M j ^ 2 :=
  sum_le_sum fun _ _ => charge_le _

theorem at_sites {I J : Type} [Fintype I] [DecidableEq J] (f : I → J)
    (hf : Function.Injective f) (M : J → ℝ) (S : Finset J) (hs : ∀ i, f i ∈ S) :
    Real.exp (-(∑ j ∈ S, charge (M j))) ≤ ∏ i, (max 1 (M (f i)))⁻¹ := by
  have hsub : univ.image f ⊆ S := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact hs i
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun j => charge (M j)) hsub
    (fun _ _ _ => charge_nn _)
  rw [sum_image hf.injOn] at hsum
  refine (Real.exp_le_exp.mpr (neg_le_neg hsum)).trans_eq ?_
  rw [Real.exp_neg, Real.exp_sum, ← prod_inv_distrib]
  exact prod_congr rfl fun i _ => congrArg Inv.inv
    (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 (M (f i)))))

theorem discount_menus {I J L X : Type} [Fintype I] [DecidableEq I]
    [DecidableEq J] [DecidableEq L]
    (s : Finset X) (code : X → I → L) (base : L) (extra : I → Finset L)
    (W : I → L → ℝ) (R : I → ℝ) {A : ℝ} (hA : 0 < A)
    (f : I → J) (hf : Function.Injective f) (M : J → ℝ) (S : X → Finset J)
    (hc : ∀ x ∈ s, ∀ i, f i ∈ S x) (ha : ∀ i, M (f i) ≤ A ∨ 1 ≤ A)
    (hn : ∀ i c, 0 ≤ W i c) (hr : ∀ i, 0 ≤ R i)
    (he : ∀ i, base ∉ extra i)
    (hs : ∀ i, ∑ c ∈ extra i, W i c ≤ M (f i) * R i)
    (hi : Set.InjOn code (s : Set X))
    (hm : ∀ x ∈ s, ∀ i, code x i ∈ insert base (extra i))
    (hb : ∀ x ∈ s, ∃ i, code x i ≠ base) :
    (∑ x ∈ s, Real.exp (-(∑ j ∈ S x, charge (M j))) * ∏ i, W i (code x i)) ≤
      A * ∏ i, (W i base + R i) := by
  let b (i : I) := max 1 (M (f i))
  have hb1 (i : I) : 1 ≤ b i := le_max_left _ _
  have hb0 (i : I) : 0 < b i := zero_lt_one.trans_le (hb1 i)
  let V (i : I) (c : L) := (b i)⁻¹ * W i c
  have hv (i : I) (c : L) : 0 ≤ V i c := mul_nonneg (inv_pos.mpr (hb0 _)).le (hn _ _)
  have hx (i : I) : (∑ c ∈ extra i, V i c) ≤ min 1 A * R i := by
    unfold V
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hs i) (inv_pos.mpr (hb0 i)).le).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hr i)
    apply (inv_mul_le_iff₀ (hb0 i)).mpr
    rw [mul_min_of_nonneg _ _ (hb0 i).le, mul_one]
    refine le_min (le_max_right _ _) ?_
    rcases ha i with ha' | ha'
    · exact ha'.trans (le_mul_of_one_le_left hA.le (hb1 _))
    · exact (le_max_right _ _).trans (le_mul_of_one_le_right (hb0 i).le ha')
  refine le_trans ?_ ((marked_product s code base extra V R hA hv he hx hi hm hb).trans ?_)
  · refine sum_le_sum fun x hxs => ?_
    unfold V
    rw [prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (at_sites f hf M (S x) (hc x hxs))
      (prod_nonneg fun i _ => hn _ _)
  · refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => add_nonneg (hv _ _) (hr _))
      (fun i _ => add_le_add ?_ le_rfl)) hA.le
    exact mul_le_of_le_one_left (hn _ _) (inv_le_one_of_one_le₀ (hb1 i))

end CritFPTAS.CA1V2J.P16.P16K3.LinkSum

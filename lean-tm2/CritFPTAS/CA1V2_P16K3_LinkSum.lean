import CritFPTAS.CA1V2_P16_alt_agy_OptCount

/-! Every selected tuple contains an error. Divide each error by a
common number in (0,1] before summing the independent menus. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkSum
open Finset
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem marked_product {I L X : Type} [Fintype I] [DecidableEq I] [DecidableEq L]
    (s : Finset X) (code : X → I → L) (base : L) (extra : I → Finset L)
    (W : I → L → ℝ) (R : I → ℝ) {A : ℝ} (hA : 0 < A)
    (hn : ∀ i c, 0 ≤ W i c)
    (he : ∀ i, base ∉ extra i)
    (hs : ∀ i, ∑ c ∈ extra i, W i c ≤ min 1 A * R i)
    (hi : Set.InjOn code (s : Set X))
    (hm : ∀ x ∈ s, ∀ i, code x i ∈ insert base (extra i))
    (hb : ∀ x ∈ s, ∃ i, code x i ≠ base) :
    (∑ x ∈ s, ∏ i, W i (code x i)) ≤ A * ∏ i, (W i base + R i) := by
  classical
  let U := min 1 A
  have hu : 0 < U := lt_min one_pos hA
  let V : I → L → ℝ := fun i c => if c = base then W i c else W i c / U
  have hv (i : I) (c : L) : 0 ≤ V i c :=
    ite_nonneg (hn _ _) (div_nonneg (hn _ _) hu.le)
  have hw (i : I) (c : L) : W i c ≤ V i c := by
    dsimp [V]
    split
    · exact le_rfl
    · apply (le_div_iff₀ hu).2
      exact mul_le_of_le_one_right (hn _ _) (min_le_left _ _)
  have hp (x : X) (hx : x ∈ s) :
      (∏ i, W i (code x i)) ≤ A * ∏ i, V i (code x i) := by
    obtain ⟨k, hk⟩ := hb x hx
    rw [← mul_prod_erase _ _ (mem_univ k), ← mul_prod_erase _ (fun i => V i (code x i)) (mem_univ k),
      ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (fun i _ => hn i _) (fun i _ => hw i _))
      (prod_nonneg fun i _ => hn i _) (mul_nonneg hA.le (hv _ _))
    exact le_trans (le_of_eq (show W k (code x k) = U * V k (code x k) by
      rw [show V k (code x k) = W k (code x k) / U from if_neg hk, mul_div_cancel₀ _ hu.ne'])) (mul_le_mul_of_nonneg_right (min_le_right _ _) (hv _ _))
  let menu (i : I) := insert base (extra i)
  have hsum (i : I) : ∑ c ∈ menu i, V i c ≤ W i base + R i := by
    unfold menu
    rw [sum_insert (he i), show V i base = W i base by simp [V]]
    refine add_le_add le_rfl ?_
    have hne (c : L) (hc : c ∈ extra i) : c ≠ base := fun h => he i (h ▸ hc)
    rw [show (∑ c ∈ extra i, V i c) = ∑ c ∈ extra i, W i c / U from
      sum_congr rfl (fun c hc => if_neg (hne c hc)), ← sum_div]
    exact (div_le_iff₀ hu).mpr ((hs i).trans_eq (mul_comm _ _))
  refine (sum_le_sum hp).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hA.le
  refine le_trans ?_ (prod_le_prod₀ (fun i _ => sum_nonneg fun c _ => hv i c)
    (fun i _ => hsum i))
  rw [prod_univ_sum menu V]
  let out (t : I → L) := ∏ i, V i (t i)
  change (∑ x ∈ s, out (code x)) ≤ _
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact Fintype.mem_piFinset.mpr (hm x hx)
  · exact fun t _ _ => prod_nonneg fun i _ => hv i _

end CritFPTAS.CA1V2J.P16.P16K3.LinkSum

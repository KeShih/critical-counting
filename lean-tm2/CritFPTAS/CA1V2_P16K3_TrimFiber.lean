import CritFPTAS.CA1V2_P16K3_Chosen

/-! Sum pure directional blocks with the set of emitters fixed. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {α β : Type} [DecidableEq β]

theorem outside (s : Finset α) (D : Finset β) (f : α → Finset β)
    (hi : Set.InjOn f (s : Set α)) (hs : ∀ a ∈ s, f a ⊆ D)
    (v : β → ℝ) (hv : ∀ y, 0 ≤ v y) :
    (∑ a ∈ s, ∏ y ∈ f a, v y) ≤ Real.exp (∑ y ∈ D, v y) := by
  have hsub : s.image f ⊆ D.powerset := by
    intro B h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (hs a ha)
  calc
    _ = ∑ B ∈ s.image f, ∏ y ∈ B, v y := (sum_image hi).symm
    _ ≤ ∑ B ∈ D.powerset, ∏ y ∈ B, v y :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => prod_nonneg fun y _ => hv y
    _ = ∏ y ∈ D, (1 + v y) := (prod_one_add _).symm
    _ ≤ ∏ y ∈ D, Real.exp (v y) := prod_le_prod₀
      (fun y _ => add_nonneg zero_le_one (hv y))
      (fun y _ => by rw [add_comm]; exact Real.add_one_le_exp _)
    _ = _ := (Real.exp_sum ..).symm

/-- The projection may contain surplus configurations. A single payment U
covers discarded components at fixed retained family. -/
theorem group (s : Finset α) (D : Finset β) (C : Finset (Finset β))
    (f : α → Finset β) (b : α → Finset β)
    (hi : Set.InjOn f (s : Set α)) (hs : ∀ a ∈ s, b a ⊆ f a)
    (hd : ∀ a ∈ s, f a \ b a ⊆ D) (hc : ∀ a ∈ s, b a ∈ C)
    (v : Finset β → β → ℝ) (hv : ∀ B y, 0 ≤ v B y)
    (W : β → ℝ) (hW : ∀ y, 0 ≤ W y)
    (A : α → ℝ) (T U : ℝ)
    (hr : ∀ a ∈ s, Real.exp (-T) * A a ≤ ∏ y ∈ f a, v (b a) y)
    (he : ∀ B ∈ s.image b, Real.exp ((∑ y ∈ D, v B y) - U) *
      (∏ y ∈ B, v B y) ≤ ∏ y ∈ B, W y) :
    Real.exp (-(T+U)) * (∑ a ∈ s, A a) ≤ ∑ B ∈ C, ∏ y ∈ B, W y := by
  have hc' : s.image b ⊆ C := by
    intro B h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact hc a ha
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hc' (f := fun B => ∏ y ∈ B, W y)
    (fun _ _ _ => prod_nonneg fun y _ => hW y))
  have hh : ∀ a ∈ s, b a ∈ s.image b := fun a ha => mem_image_of_mem b ha
  rw [← sum_fiberwise_of_maps_to hh A, Finset.mul_sum]
  refine sum_le_sum fun B hB => ?_
  let r := s.filter fun a => b a = B
  have hsub : ∀ a ∈ r, B ⊆ f a := by
    intro a ha
    obtain ⟨ha,heq⟩ := mem_filter.mp ha
    exact heq ▸ hs a ha
  let g := fun a => f a \ B
  have hg : Set.InjOn g (r : Set α) := by
    intro a ha a' ha' heq
    apply hi (mem_filter.mp ha).1 (mem_filter.mp ha').1
    exact (sdiff_union_of_subset (hsub a ha)).symm.trans
      ((congrArg (fun z => z ∪ B) heq).trans (sdiff_union_of_subset (hsub a' ha')))
  have hd' : ∀ a ∈ r, g a ⊆ D := fun a ha => by
    obtain ⟨ha,hba⟩ := mem_filter.mp ha
    unfold g
    rw [← hba]
    exact hd a ha
  have hp : Real.exp (-T) * (∑ a ∈ r, A a) ≤
      (∑ a ∈ r, ∏ y ∈ g a, v B y) * ∏ y ∈ B, v B y := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_le_sum fun a ha => (hr a (mem_filter.mp ha).1).trans_eq ?_
    rw [(mem_filter.mp ha).2,prod_sdiff (hsub a ha)]
  refine le_trans ?_ (he B hB)
  rw [neg_add, add_comm (-T), Real.exp_add, mul_assoc,sub_eq_add_neg,
    add_comm _ (-U), Real.exp_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hp.trans ?_) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (outside r D g hg hd' _ (hv B))
    (prod_nonneg fun y _ => hv B y)

end CritFPTAS.CA1V2J.P16.P16K3.Principal.Mixed.Trim

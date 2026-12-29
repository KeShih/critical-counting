import CritFPTAS.CA1V2_P16K3_G6Cycle

/-! Forward and reverse row estimates can distribute the gain differently.
Only the product of their two tilts is prescribed for unpinned rows. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.G6
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
   (S : Finset (ι → α)) (w f g : α → ℝ)

omit [Fintype ι] [DecidableEq ι] in
theorem after_bound {T : Finset (ι → α)} (h : T ⊆ S) (hf : ∀ a, 0 ≤ f a)
    (hwf : ∀ a, w a ≤ f a)
    {j i : ι} {a : α} {C : ℝ} (hc : ∑ b ∈ after S j i a, f b ≤ C) :
    ∑ b ∈ after T j i a, w b ≤ C := by
  have hs : after T j i a ⊆ after S j i a := by
    intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨h (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩,rfl⟩
  exact (sum_le_sum (fun b _ => hwf b)).trans
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hf _)).trans hc)


def mask (D : Finset ι) (i : ι) (a : α) : ℝ := if i ∈ D then w a else f a

omit [DecidableEq α] in
theorem split {cost : α → ℕ} {c : ℝ} {D : Finset ι} {t : ℕ} {u : ι → α}
    (ht : (∑ i ∈ univ \ D, cost (u i)) = t)
    (hfg : ∀ i, w (u i) ^ 2 * Real.exp (2*c*(cost (u i) : ℝ)) ≤ f (u i) * g (u i)) :
    ((∏ i, w (u i)) * Real.exp (c * t)) ^ 2 ≤
      (∏ i, mask w f D i (u i)) * ∏ i, mask w g D i (u i) := by
  let F (i : ι) := if i ∈ D then (0 : ℝ) else (cost (u i) : ℝ)
  have he : ∑ i, F i = t := by
    rw [← ht,Nat.cast_sum]
    refine (sum_subset (s₁ := univ \ D) (s₂ := univ) (f := F) (subset_univ _)
      (fun i _ hi => if_pos (by simpa using hi))).symm.trans ?_
    exact sum_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,show c * (t : ℝ) + c * t = 2*c*(∑ i, F i) by
    rw [he]; ring, mul_sum,Real.exp_sum,sq,← prod_mul_distrib,← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le)
    (fun i _ => ?_)
  by_cases hi : i ∈ D
  · simp [mask,F,hi]
  simpa only [mask,F,if_neg hi,sq] using hfg i

variable (hw : ∀ a, 0 ≤ w a) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (E : ι → ι → Prop) (he : Crosses E) (C R : ℝ)
    (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hC : ∀ j i, E j i → ∀ a, ∑ b ∈ after S j i a, f b ≤ C)
    (hR : ∀ j i, E j i → ∀ b, ∑ a ∈ after S i j b, g a ≤ R)
include hw hf hg he hc hr hC hR

theorem weighted {T : Finset (ι → α)} (h : T ⊆ S) (x : ι → α)
    (D : Finset ι) (hD : D.Nonempty) (cost : α → ℕ) (t : ℕ) (c : ℝ)
    (ht : ∀ u ∈ T, (∑ i ∈ univ \ D, cost (u i)) = t)
    (hfg : ∀ u ∈ S, ∀ i, w (u i) ^ 2 * Real.exp (2*c*(cost (u i) : ℝ)) ≤
      f (u i) * g (u i)) :
    (∑ u ∈ T, ∏ i, w (u i)) ≤ price T (fun _ => w) x D *
        Real.sqrt (C ^ ((univ \ D).card) * R ^ ((univ \ D).card)) *
          Real.exp (-c * t) := by
  have hn (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (i : ι) (a : α) :
      0 ≤ mask w f D i a := by
    unfold mask
    split_ifs
    · exact hw _
    exact hf _
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),sum_mul]
  have hp := pin T (mask w f D) x (mask w g D)
    (fun u => (∏ i, w (u i)) * Real.exp (c * t)) (hn _ hf) (hn _ hg)
    (fun u hu => split w f g (cost := cost) (c := c) (D := D) (u := u) (ht u hu) (hfg u (h hu)))
    E he (fun _ => C) (fun _ => R) (fun _ => hc) (fun _ => hr) D hD
    (fun j i e hi a => after_bound S _ f h hf
      (fun b => (show mask w f D i b = f b from if_neg hi).le) (hC j i e a))
    (fun j i e hj b => after_bound S _ g h hg
      (fun b => (show mask w g D j b = g b from if_neg hj).le) (hR j i e b))
    (fun i hi => by funext a; simp [mask,hi])
  have heq : price T (mask w f D) x D = price T (fun _ => w) x D := by
    unfold price
    exact sum_congr rfl fun u _ => prod_congr rfl fun i hi => if_pos hi
  rwa [heq,prod_const,prod_const] at hp

theorem weighted_pin {T : Finset (ι → α)} (h : T ⊆ S)
    (v : ι) (cost : α → ℕ) (t : ℕ) (c : ℝ)
    (ht : ∀ u ∈ T, (∑ i, cost (u i)) - cost (u v) = t)
    (hfg : ∀ u ∈ S, ∀ i, w (u i) ^ 2 * Real.exp (2*c*(cost (u i) : ℝ)) ≤
      f (u i) * g (u i)) :
    (∑ u ∈ T, ∏ i, w (u i)) ≤
      ((∑ a ∈ T.image (fun u => u v), w a) *
        Real.sqrt (C ^ (Fintype.card ι - 1) * R ^ (Fintype.card ι - 1))) *
          Real.exp (-c * t) := by
  by_cases hs : T.Nonempty
  · obtain ⟨x,_⟩ := hs
    have hp := weighted S w f g hw hf hg E he C R hc hr hC hR h x {v}
      (singleton_nonempty v) cost t c (fun u hu => by
        have hm := ht u hu
        rw [← add_sum_erase _ (fun i => cost (u i)) (mem_univ v)] at hm
        rw [show univ \ ({v} : Finset ι) = univ.erase v by ext i; simp]
        omega) hfg
    rw [price_one,card_sdiff_of_subset (subset_univ _),card_univ,card_singleton] at hp
    exact hp
  rw [not_nonempty_iff_eq_empty.mp hs]
  simp

theorem weighted_pair {j i : ι} (hne : j ≠ i)
    (hfg : ∀ u ∈ S, ∀ i, w (u i) ^ 2 ≤ f (u i) * g (u i)) :
    (∑ u ∈ S, ∏ i, w (u i)) ≤
      ((∑ p ∈ S.image (fun u => (u j,u i)), w p.1 * w p.2) *
        Real.sqrt (C ^ (Fintype.card ι - 2) * R ^ (Fintype.card ι - 2))) := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,_⟩ := hs
    have hp := weighted S w f g hw hf hg E he C R hc hr hC hR (Subset.refl S) x {j,i}
      (insert_nonempty j _) (fun _ => 0) 0 0 (by simp)
      (fun u hu r => by simpa using hfg u hu r)
    rw [price_pair _ _ _ hne,card_sdiff_of_subset (subset_univ _),card_univ,
      card_insert_of_notMem (show j ∉ ({i} : Finset ι) by simp [hne]),card_singleton] at hp
    simpa using hp
  rw [not_nonempty_iff_eq_empty.mp hs]
  simp

end CritFPTAS.CA1V2J.P16.P16K3.G6
end

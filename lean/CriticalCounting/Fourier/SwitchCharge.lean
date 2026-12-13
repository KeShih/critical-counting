import CriticalCounting.Fourier.SwitchMass

open scoped BigOperators
open Finset

namespace CriticalCounting.Fourier

/-- Charge each element of a finite bad set to a distinct target/tag pair.
This is useful without constructing a probability-space quotient. -/
theorem switching_charge {α β γ : Type*} [Fintype β] [Fintype γ]
    (S : Finset α) (encode : α → β × γ) (w : α → ℝ) (v : β → ℝ)
    (scale : ℝ) (hs : 0 ≤ scale) (hv : ∀ b, 0 ≤ v b)
    (hi : Set.InjOn encode (S : Set α))
    (hr : ∀ a ∈ S, w a = scale * v (encode a).1) :
    (∑ a ∈ S, w a) ≤ scale * Fintype.card γ * ∑ b, v b := by
  classical
  calc
    _ = ∑ a ∈ S, scale * v (encode a).1 := Finset.sum_congr rfl hr
    _ = ∑ x ∈ S.image encode, scale * v x.1 := by
      rw [Finset.sum_image]
      exact fun a ha b hb h => hi ha hb h
    _ ≤ ∑ x : β × γ, scale * v x.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ =>
        mul_nonneg hs (hv x.1))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- Exact product-law ratio for setting the variables in S, without
any restriction on which of the two values they are set to. -/
theorem restrictionMass_fill_ratio {n : ℕ} (p : ℝ) (hp : p < 1) (r t : Restriction n)
    (S : Finset (Fin n))
    (hfree : ∀ i ∈ S, r i = none)
    (hfixed : ∀ i ∈ S, ∃ b, t i = some b)
    (hsame : ∀ i ∉ S, r i = t i) :
    restrictionMass p r = (p / ((1-p)/2)) ^ S.card * restrictionMass p t := by
  classical
  have hn : (1-p)/2 ≠ 0 := (div_pos (sub_pos.mpr hp) (by norm_num)).ne'
  have hr (i : Fin n) :
      atom p (r i) = (if i ∈ S then p / ((1-p)/2) else 1) * atom p (t i) := by
    by_cases hm : i ∈ S
    · obtain ⟨b, hb⟩ := hfixed i hm
      rw [if_pos hm, hfree i hm, hb]
      exact (div_mul_cancel₀ p hn).symm
    · rw [if_neg hm, one_mul, hsame i hm]
  unfold restrictionMass
  simp only [hr, Finset.prod_mul_distrib]
  rw [← Finset.prod_filter (fun i => i ∈ S)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]

end CriticalCounting.Fourier

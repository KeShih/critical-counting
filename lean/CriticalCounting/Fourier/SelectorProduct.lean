import CriticalCounting.Fourier.SelectorAssembly

/-! Degree bookkeeping for products with the ANOVA truncation of a validity test. -/

open Finset

namespace CriticalCounting.Integration.Selector

variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}

def DependsOn (S : Finset (Fin m)) (f : (∀ i, Ω i) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

theorem anova_depends (A : Finset (Fin m)) (f : (∀ i, Ω i) → ℝ) :
    DependsOn A (anova μ A f) := by
  intro x y hxy
  simp only [anova_eq_sum_anovaKernel, anovaKernel]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ A
  · simp [anovaFac, hi, hxy i hi]
  · simp [anovaFac, hi]

theorem anova_of_missing_coordinate (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    {S B : Finset (Fin m)} {f : (∀ i, Ω i) → ℝ}
    (hf : DependsOn S f) (hmiss : ¬ B ⊆ S) (x : ∀ i, Ω i) :
    anova μ B f x = 0 := by
  classical
  obtain ⟨i, hiB, hiS⟩ := Finset.not_subset.mp hmiss
  have avg (y : ∀ i, Ω i) : (∑ z, condKernel μ S y z * f z) = f y := by
    calc
      _ = ∑ z, condKernel μ S y z * f y := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases h : ∀ j ∈ S, z j = y j
        · rw [hf z y h]
        · have hz : condKernel μ S y z = 0 := by
            by_contra hn
            apply h
            intro j hj
            by_contra hne
            exact hn (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [condFac, hj, hne]))
          rw [hz, zero_mul, zero_mul]
      _ = _ := by rw [← Finset.sum_mul, sum_condKernel hμ1, one_mul]
  have ker (z : ∀ i, Ω i) : (∑ y, anovaKernel μ B x y * condKernel μ S y z) = 0 := by
    simp only [anovaKernel, condKernel, condFac, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := Ω) (fun j u => anovaFac μ B x j u *
      (if j ∈ S then (if z j = u then (1 : ℝ) else 0) else μ j (z j)))]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [anovaFac, hiB, hiS, ← Finset.sum_mul, Finset.sum_sub_distrib, hμ1 i]
  rw [anova_eq_sum_anovaKernel]
  calc
    _ = ∑ y, anovaKernel μ B x y * ∑ z, condKernel μ S y z * f z := by
      exact Finset.sum_congr rfl fun y _ => by rw [avg]
    _ = 0 := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun z _ => by rw [← Finset.sum_mul, ker, zero_mul]

theorem anova_trunc_product_vanish (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (f g : (∀ i, Ω i) → ℝ) (j k : ℕ) {B : Finset (Fin m)} (hB : j+k < B.card)
    (x : ∀ i, Ω i) :
    anova μ B (fun y => anovaTrunc μ j f y * anovaTrunc μ k g y) x = 0 := by
  classical
  rw [anova_eq_sum_anovaKernel]
  simp only [anovaTrunc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro A hA
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro C hC
  rw [← anova_eq_sum_anovaKernel]
  apply anova_of_missing_coordinate hμ1 (S := A ∪ C)
  · intro u v huv
    change anova μ C f u * anova μ A g u = anova μ C f v * anova μ A g v
    rw [anova_depends C f u v (fun i hi => huv i (Finset.mem_union_right _ hi)),
      anova_depends A g u v (fun i hi => huv i (Finset.mem_union_left _ hi))]
  · intro hsub
    have ha := (Finset.mem_filter.mp hA).2
    have hc := (Finset.mem_filter.mp hC).2
    have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega


/-- Exact truncated product transfer in squared L², requiring no positive
lower bound on the masses. The multiplicative factor is M². -/
theorem bounded_multiplier_trunc_error (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (f w : (∀ i, Ω i) → ℝ)
    (j : ℕ) (M : ℝ) (hw : ∀ x, |w x| ≤ M) :
    (∑ x : ∀ i, Ω i, (∏ i, μ i (x i)) *
      (f x * w x - anovaTrunc μ j f x * w x)^2) ≤
    M^2 *
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => j.succ ≤ A.card),
        ∑ x : ∀ i, Ω i, (∏ i, μ i (x i)) * (anova μ A f x)^2 := by
  classical
  rw [← anova_trunc_error_eq hμ1 f j, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hs : (w x)^2 ≤ M^2 := by
    have h := mul_self_le_mul_self (abs_nonneg (w x)) (hw x)
    nlinarith only [h, sq_abs (w x)]
  calc
    _ = ((∏ i, μ i (x i)) * (f x - anovaTrunc μ j f x)^2) * (w x)^2 := by ring
    _ ≤ ((∏ i, μ i (x i)) * (f x - anovaTrunc μ j f x)^2) * M^2 :=
      mul_le_mul_of_nonneg_left hs
        (mul_nonneg (Finset.prod_nonneg fun i _ => hμ0 i (x i)) (sq_nonneg _))
    _ = _ := by ring


def productMass (μ : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∏ i, μ i (x i)

def HasL2Degree (μ : ∀ i, Ω i → ℝ) (j : ℕ) (f : (∀ i, Ω i) → ℝ) : Prop :=
  (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => j.succ ≤ A.card),
      ∑ x : ∀ i, Ω i, productMass μ x * (anova μ A f x)^2) = 0

theorem trunc_eq_on_support (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1) {j : ℕ} {f : (∀ i, Ω i) → ℝ}
    (h : HasL2Degree μ j f) {x : ∀ i, Ω i} (hx : 0 < productMass μ x) :
    f x = anovaTrunc μ j f x := by
  unfold HasL2Degree productMass at h
  rw [← anova_trunc_error_eq hμ1 f j] at h
  have hterm := Finset.single_le_sum
    (f := fun y : (∀ i, Ω i) => productMass μ y * (f y - anovaTrunc μ j f y)^2)
    (fun y _ => mul_nonneg (Finset.prod_nonneg fun i _ => hμ0 i (y i)) (sq_nonneg _))
    (Finset.mem_univ x)
  change productMass μ x * (f x - anovaTrunc μ j f x)^2 ≤
    ∑ y : (∀ i, Ω i), (∏ i, μ i (y i)) * (f y - anovaTrunc μ j f y)^2 at hterm
  rw [h] at hterm
  by_contra he
  exact (not_lt_of_ge hterm) (mul_pos hx (sq_pos_of_ne_zero (sub_ne_zero.mpr he)))

/-- ANOVA components at positive-mass tuples are independent of arbitrary
changes at null tuples. -/
theorem anova_eq_on_support (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (A : Finset (Fin m)) (f g : (∀ i, Ω i) → ℝ)
    (hfg : ∀ y, 0 < productMass μ y → f y = g y)
    (x : ∀ i, Ω i) (hx : 0 < productMass μ x) :
    anova μ A f x = anova μ A g x := by
  classical
  simp only [anova_eq_sum_anovaKernel]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : 0 < productMass μ y
  · rw [hfg y hy]
  · have hy0 : productMass μ y = 0 :=
      le_antisymm (le_of_not_gt hy) (Finset.prod_nonneg fun i _ => hμ0 i (y i))
    obtain ⟨i, hi, hiy⟩ := Finset.prod_eq_zero_iff.mp hy0
    have hix : μ i (x i) ≠ 0 := Finset.prod_ne_zero_iff.mp hx.ne' i hi
    have hin : y i ≠ x i := fun h => hix (h ▸ hiy)
    have hK : anovaKernel μ A x y = 0 := by
      unfold anovaKernel
      apply Finset.prod_eq_zero hi
      by_cases hm : i ∈ A <;> simp [anovaFac, hm, hin, hiy]
    simp [hK]

/-- Degree is subadditive in L² even when some coordinate atoms have zero mass. -/
theorem l2_degree_mul (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    {j k : ℕ} {f g : (∀ i, Ω i) → ℝ}
    (hf : HasL2Degree μ j f) (hg : HasL2Degree μ k g) :
    HasL2Degree μ (j+k) (fun x => f x * g x) := by
  classical
  unfold HasL2Degree
  apply Finset.sum_eq_zero
  intro A hA
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : 0 < productMass μ x
  · have hfg (y : ∀ i, Ω i) (hy : 0 < productMass μ y) :
        f y * g y = anovaTrunc μ j f y * anovaTrunc μ k g y := by
      rw [← trunc_eq_on_support hμ0 hμ1 hf hy, ← trunc_eq_on_support hμ0 hμ1 hg hy]
    have hh := anova_eq_on_support hμ0 A (fun y => f y * g y)
      (fun y => anovaTrunc μ j f y * anovaTrunc μ k g y) hfg x hx
    rw [hh, anova_trunc_product_vanish hμ1 f g j k (Finset.mem_filter.mp hA).2 x]
    simp
  · have hz : productMass μ x = 0 :=
      le_antisymm (le_of_not_gt hx) (Finset.prod_nonneg fun i _ => hμ0 i (x i))
    simp [hz]


theorem anova_trunc_hasL2Degree (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (f : (∀ i, Ω i) → ℝ) (j : ℕ) : HasL2Degree μ j (anovaTrunc μ j f) := by
  classical
  unfold HasL2Degree
  apply Finset.sum_eq_zero
  intro B hB
  apply Finset.sum_eq_zero
  intro x _
  suffices hz : anova μ B (anovaTrunc μ j f) x = 0 by simp [hz]
  rw [anova_eq_sum_anovaKernel]
  simp only [anovaTrunc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro A hA
  rw [← anova_eq_sum_anovaKernel]
  apply anova_of_missing_coordinate hμ1 (anova_depends A f)
  intro hsub
  have hcard := Finset.card_le_card hsub
  have ha := (Finset.mem_filter.mp hA).2
  have hb := (Finset.mem_filter.mp hB).2
  omega

/-- Final selector multiplier estimate: squared L² error, plus the degree of
the truncated product. The input multiplier degree is in L², so null atoms
are allowed. -/
theorem validity_multiplier_transfer (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (tests : List (CriticalCounting.Fourier.SelectorCNF.Test Ω))
    (w : (∀ i, Ω i) → ℝ) (j k : ℕ) (M : ℝ)
    (hw : ∀ x, |w x| ≤ M) (hdeg : HasL2Degree μ k w) :
    ((∑ x : ∀ i, Ω i, productMass μ x *
      (CriticalCounting.Fourier.SelectorCNF.value tests x * w x -
        anovaTrunc μ j (CriticalCounting.Fourier.SelectorCNF.value tests) x * w x)^2) ≤
      M^2 * (4 * Real.exp (-Real.log (257 / 256) * (j.succ : ℝ)))) ∧
      HasL2Degree μ (j+k)
        (fun x => anovaTrunc μ j (CriticalCounting.Fourier.SelectorCNF.value tests) x * w x) := by
  constructor
  · exact (bounded_multiplier_trunc_error hμ0 hμ1 _ w j M hw).trans
      (mul_le_mul_of_nonneg_left (anova_tail_of_selectorCNF hμ0 hμ1 tests j.succ) (sq_nonneg M))
  · exact l2_degree_mul hμ0 hμ1 (anova_trunc_hasL2Degree hμ1 _ j) hdeg

end CriticalCounting.Integration.Selector

import CriticalCounting.Fourier.SwitchTheorem
import CriticalCounting.Integration.Anova

/-!
# From the Boolean switching estimate to a product-space tail

The switching argument gives a moment bound before it gives a tail.  We use
that moment directly; the endpoint moment does NOT follow from the Boolean
tail alone.  The finite transfer below takes the selector identity as an
explicit hypothesis.  The separate assembly module discharges that hypothesis.
-/

open Finset

namespace CriticalCounting.Fourier.Switch

/-- The degree moment at 129/128 for a Boolean width-two formula. -/
theorem twoCNF_indicator_moment {n : ℕ} (F : Formula n)
    (hw : ∀ c ∈ F, c.length ≤ 2) :
    spectralMoment (indicator F) (129 / 128) ≤ 4 := by
  have hm := finite_depth_moment (restrictionMass (n := n) (1 / 128))
    (fun r => (twoCNFTree F r).depth) n (fun r => twoCNFTree_depth F r hw)
    (mass_nonneg (by norm_num) (by norm_num)) (canonical_depth_tail F hw)
  rw [restriction_mass_bridge] at hm
  have hn : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hd := mul_le_mul_of_nonneg_left hm hn.le
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at hd
  rw [show (129 / 128 : ℝ) = 1 + (1 / 128) * (2 - 1) by norm_num]
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [← spectralMoment_restrict]
  refine le_trans ?_ hd
  apply Finset.sum_le_sum
  intro M _
  apply mul_le_mul_of_nonneg_left _
    (maskWeight_nonneg (p := 1 / 128) (by norm_num) (by norm_num) M)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  have he : (twoCNFTree F (packRestriction M y)).eval =
      fun x => indicator F (fill M x y) := by
    funext x
    rw [twoCNFTree_eval F _ hw x, realize_pack]
  rw [← he]
  exact moment_le_of_degree (twoCNFTree F (packRestriction M y)).eval 2
    (by norm_num) (twoCNFTree F (packRestriction M y)).depth
    (DecisionTree.coeff_zero_of_depth_lt _) (DecisionTree.eval_sq_le_one _)

end CriticalCounting.Fourier.Switch

namespace CriticalCounting.Integration.Selector

/-- A finite scalar transfer. The only problem-specific inputs are the moment
bound hM and the weighted selector identity hid. No strictly positive atoms,
lower bound on k, or comparison of k with n is assumed. -/
theorem selector_moment_tail {ι : Type*} [Fintype ι] {n : ℕ}
    (μ : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (M : ι → ι → ℝ) (hM : ∀ x y, M x y ≤ 4)
    (w : Finset (Fin n) → ℝ) (hw : ∀ A, 0 ≤ w A)
    (hid : (∑ x, ∑ y, μ x * μ y * M x y) =
      ∑ A : Finset (Fin n), ((1 + (129 / 128 : ℝ)) / 2) ^ A.card * w A)
    (k : ℕ) :
    (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => k ≤ A.card), w A) ≤
      4 * Real.exp (-Real.log (257 / 256) * (k : ℝ)) := by
  classical
  let t : ℝ := 257 / 256
  have ht : 1 ≤ t := by norm_num [t]
  have ht₀ : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [show (1 + (129 / 128 : ℝ)) / 2 = t by norm_num [t]] at hid
  have hm : (∑ A : Finset (Fin n), t ^ A.card * w A) ≤ 4 := by
    rw [← hid]
    calc
      _ ≤ ∑ x, ∑ y, μ x * μ y * 4 := by
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hM x y) (mul_nonneg (hμ x) (hμ y))
      _ = 4 := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one, one_mul]
  have hpow : t ^ k = Real.exp (Real.log t * (k : ℝ)) := by
    rw [mul_comm (Real.log t), Real.exp_nat_mul, Real.exp_log ht₀]
  change _ ≤ 4 * Real.exp (-Real.log t * (k : ℝ))
  rw [neg_mul, Real.exp_neg, ← hpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos ht₀ k)]
  rw [mul_comm _ (t ^ k), Finset.sum_filter, Finset.mul_sum]
  refine le_trans ?_ hm
  apply Finset.sum_le_sum
  intro A _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht h) (hw A)
  · rw [mul_zero]
    exact mul_nonneg (pow_nonneg ht₀.le _) (hw A)

variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}

/-- Finite Pythagoras on an arbitrary family of ANOVA supports. -/
theorem anova_family_energy (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (f : (∀ i, Ω i) → ℝ) (S : Finset (Finset (Fin m))) :
    (∑ x : ∀ i, Ω i, (∏ i, μ i (x i)) * (∑ A ∈ S, anova μ A f x) ^ 2) =
      ∑ A ∈ S, ∑ x : ∀ i, Ω i, (∏ i, μ i (x i)) * (anova μ A f x) ^ 2 := by
  classical
  simp only [pow_two, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.sum_comm]
  apply Finset.sum_eq_single_of_mem A hA
  intro B _ hBA
  exact anova_orthogonal hμ1 (Ne.symm hBA) f f

/-- Truncation keeps degree at most k, so the discarded tail starts at k+1. -/
theorem anova_trunc_error_eq (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (f : (∀ i, Ω i) → ℝ) (k : ℕ) :
    (∑ x : ∀ i, Ω i, (∏ i, μ i (x i)) * (f x - anovaTrunc μ k f x) ^ 2) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => k.succ ≤ A.card),
        ∑ x : ∀ i, Ω i, (∏ i, μ i (x i)) * (anova μ A f x) ^ 2 := by
  classical
  let S := Finset.univ.filter (fun A : Finset (Fin m) => k.succ ≤ A.card)
  have hres (x : ∀ i, Ω i) :
      f x - anovaTrunc μ k f x = ∑ A ∈ S, anova μ A f x := by
    apply sub_eq_iff_eq_add.mpr
    calc
      f x = ∑ A : Finset (Fin m), anova μ A f x := (sum_anova μ f x).symm
      _ = _ := by
        symm
        simpa only [S, Nat.succ_le_iff, not_lt, anovaTrunc] using
          (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin m)))
            (fun A => k < A.card) (fun A => anova μ A f x))
  simp_rw [hres]
  exact anova_family_energy hμ1 f S

end CriticalCounting.Integration.Selector

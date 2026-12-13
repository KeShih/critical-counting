import CriticalCounting.Fourier.SwitchMass

open scoped BigOperators
open Finset

namespace CriticalCounting.Fourier

theorem finite_depth_moment {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (D : ι → ℕ) (N : ℕ) (hD : ∀ x, D x ≤ N)
    (hw : ∀ x, 0 ≤ w x)
    (hPr : ∀ j : ℕ, (∑ x, if j ≤ D x then w x else 0) ≤ 2 * (1 / 4 : ℝ)^j) :
    (∑ x, w x * (2 : ℝ)^(D x)) ≤ 4 := by
  classical
  calc
    _ ≤ ∑ x, w x * ∑ j ∈ Finset.range (N+1), if j ≤ D x then (2 : ℝ)^j else 0 := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      simpa using (Finset.single_le_sum (f := fun j : ℕ =>
        if j ≤ D x then (2 : ℝ)^j else 0)
        (fun j _ => by split_ifs <;> positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hD x))))
    _ = ∑ j ∈ Finset.range (N+1), (2 : ℝ)^j * ∑ x, if j ≤ D x then w x else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> ring
    _ ≤ ∑ j ∈ Finset.range (N+1), (2 : ℝ)^j * (2 * (1 / 4 : ℝ)^j) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hPr j) (by positivity)
    _ = 2 * ∑ j ∈ Finset.range (N+1), (1 / 2 : ℝ)^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm, ← mul_pow]
      norm_num
    _ ≤ 4 := by
      have geo (m : ℕ) : (∑ j ∈ Finset.range m, (1/2 : ℝ)^j) ≤ 2 := by
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ']
          simp only [pow_succ', pow_zero, ← Finset.mul_sum]
          linarith
      linarith [geo (N+1)]

/-- Explicit scalar version of the Appendix B Boolean transfer. The only
unproved ingredient for 2-CNF is now the bound on the canonical trees. -/
theorem tail_le_of_ternaryDepthTail {n : ℕ} (f : Cube n → ℝ) (k : ℕ)
    (t : Restriction n → DecisionTree n) (hD : ∀ r, (t r).depth ≤ n)
    (heval : ∀ r x, (t r).eval x = f (realize r x))
    (hPr : ∀ j : ℕ,
      (∑ r : Restriction n, if j ≤ (t r).depth then restrictionMass (1/128) r else 0)
        ≤ 2 * (1 / 4 : ℝ)^j) :
    tail f k ≤ 4 * Real.exp (-Real.log (129 / 128) * (k : ℝ)) := by
  have hm := finite_depth_moment (restrictionMass (n := n) (1/128))
    (fun r => (t r).depth) n hD (mass_nonneg (by norm_num) (by norm_num)) hPr
  rw [restriction_mass_bridge] at hm
  have hn : (0 : ℝ) < (2 : ℝ)^n := by positivity
  have hm' := mul_le_mul_of_nonneg_left hm hn.le
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at hm'
  have h := tail_le_of_treeDepthMoment f (1/128) 2 4 (by norm_num) (by norm_num)
    (by norm_num) k (fun M y => t (packRestriction M y))
    (fun M y => funext fun x => by rw [heval, realize_pack]) hm'
  convert h using 3; norm_num

end CriticalCounting.Fourier

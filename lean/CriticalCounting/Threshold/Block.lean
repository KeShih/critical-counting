import CriticalCounting.Threshold.Scan

/-!
# A block of scans

The pairs can have arbitrary nonnegative weights. For a fixed orientation,
the starting point and the stopping position both range over `Fin d`.
-/

namespace CriticalCounting.Threshold
open Finset
noncomputable section
variable {d : ℕ}

/-- First of two slots, with ties broken to the left. -/
def earlier (i j : Fin d) := if rank i ≤ rank j then i else j

theorem earlier_rank (i j : Fin d) :
    rank (earlier i j) = min (rank i) (rank j) := by
  unfold earlier
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

/-- An ordering for each cyclic start. The two permutations give the positions
of the endpoints of each pair, as functions of the starting point. -/
structure Block (d : ℕ) where
  row : Fin d → Row d
  initial : ℝ
  start : ∀ i, (row i).b 0 = initial
  pairs : ℕ
  weight : Fin pairs → ℝ
  nonneg : ∀ e, 0 ≤ weight e
  left : Fin pairs → Equiv.Perm (Fin d)
  right : Fin pairs → Equiv.Perm (Fin d)
  split : ∀ i (j : Fin d), (row i).w j.val =
    ∑ e, if earlier (left e i) (right e i) = j then weight e else 0

namespace Block
variable (s : Block d)

private lemma credit_at (i : Fin d) :
    (∑ j : Fin d, credit (d+1) (rank j) * (s.row i).w j.val) =
      ∑ e, credit (d+1) (min (rank (s.left e i)) (rank (s.right e i))) * s.weight e := by
  simp_rw [s.split, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [mul_ite, earlier_rank]

/-- Summing the triangular correction over all starts pays for early exits. -/
theorem credit_nonneg (hd : 2 ≤ d) :
    0 ≤ ∑ i, ∑ j : Fin d, credit (d+1) (rank j) * (s.row i).w j.val := by
  simp_rw [s.credit_at]
  rw [sum_comm]
  apply sum_nonneg
  intro e _
  rw [← sum_mul]
  exact mul_nonneg (pair_credit (s.left e) (s.right e) hd) (s.nonneg e)

/-- The potential inequality averaged over both choices in one block. -/
theorem potential (hd : 2 ≤ d) :
    (∑ i, ∑ j : Fin d, (s.row i).exitCost j.val) / (d : ℝ)^2 ≤ K - s.initial := by
  have h := sum_le_sum (s := univ) fun i _ => (s.row i).telescope hd
  simp_rw [s.start] at h
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [div_le_iff₀ (by positivity)]
  linarith only [h, s.credit_nonneg hd]

end Block
end
end CriticalCounting.Threshold

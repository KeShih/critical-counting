import DegreeFree.Threshold.Moment
import Mathlib.Algebra.BigOperators.Field

/-!
The average over the still available take positions, with the amplification
of each position up to its take. Removing the first term gives an exact
one-step recurrence. This lets the proof use the block estimate inside
a backward dynamic program.
-/

namespace CriticalCounting.Threshold
open Finset
noncomputable section

def reserve (b : ℝ) := 99 * (K - b)

lemma reserve_bounds {b : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) : 1 ≤ reserve b ∧ reserve b ≤ 100 := by
  unfold reserve K
  constructor <;> linarith [hb.1,hb.2]

variable {d : ℕ}
namespace Row
variable (s : Row d)

def fund (j : ℕ) : ℝ :=
  99 * denom s.a j * ((∑ k ∈ range d, s.exitCost k) - ∑ k ∈ range j, s.exitCost k)

def capacity (j : ℕ) : ℝ := s.fund j / ((d : ℝ) - j)

theorem coeff_bounds (hd : 2 ≤ d) {j : ℕ} (hj : j < d) :
    0 ≤ s.a j ∧ s.a j ≤ 1/3 := by
  obtain ⟨h,h',h'',h₀⟩ := s.pair j hj
  have h1 : (2:ℝ) ≤ d := by exact_mod_cast hd
  constructor <;> nlinarith

theorem fund_step (hd : 2 ≤ d) {j : ℕ} (hj : j < d) :
    s.fund j * (1 - 3/2 * s.a j) = s.fund (j+1) + reserve (s.r j) := by
  have hp := (s.bound hd (j+1) hj).1
  have he : denom s.a (j+1) * s.exitCost j = K - s.r j :=
    mul_div_cancel₀ _ hp.ne'
  rw [denom_succ] at he
  rw [fund,fund,denom_succ,sum_range_succ,reserve]
  linarith only [he]

theorem fund_bound (hd : 2 ≤ d) {j : ℕ} (hj : j ≤ d) :
    (d:ℝ)-j ≤ s.fund j := by
  induction hj using Nat.decreasingInduction with
  | self => simp [fund]
  | of_succ j hj ih =>
    have h1 := (reserve_bounds (s.r_bound j hj)).1
    have h2 := s.fund_step hd hj
    have h3 := s.coeff_bounds hd hj
    have hp : (j:ℝ) < d := by exact_mod_cast hj
    rw [Nat.cast_succ] at ih
    have hn : 0 ≤ s.fund j := by
      by_contra! hh
      have h4 := mul_nonpos_of_nonpos_of_nonneg hh.le (show 0 ≤ 1-3/2*s.a j by linarith [h3.2])
      linarith
    linarith only [ih,h1,h2,mul_nonneg hn h3.1]

theorem fund_eq {j : ℕ} (hj : j ≤ d) :
    ((d:ℝ)-j) * s.capacity j = s.fund j := by
  rcases hj.eq_or_lt with rfl|hj
  · simp [capacity,fund]
  · exact mul_div_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast hj.ne'))

theorem one_le_capacity (hd : 2 ≤ d) {j : ℕ} (hj : j < d) : 1 ≤ s.capacity j := by
  have h : (j:ℝ) < d := by exact_mod_cast hj
  rw [capacity,le_div_iff₀ (sub_pos.mpr h),one_mul]
  exact s.fund_bound hd hj.le

theorem capacity_nonneg (hd : 2 ≤ d) {j : ℕ} (hj : j ≤ d) : 0 ≤ s.capacity j := by
  rcases hj.eq_or_lt with rfl|hj
  · simp [capacity]
  · exact zero_le_one.trans (s.one_le_capacity hd hj)

theorem capacity_step (hd : 2 ≤ d) {j : ℕ} (hj : j < d) :
    ((d:ℝ)-j) * s.capacity j * (1 - 3/2 * s.a j) =
      ((d:ℝ)-j-1) * s.capacity (j+1) + reserve (s.r j) := by
  rw [s.fund_eq hj.le, s.fund_step hd hj, ← s.fund_eq (j := j+1) hj,Nat.cast_succ,← sub_sub]

theorem capacity_start : s.capacity 0 = 99 * (∑ j : Fin d, s.exitCost j.val) / (d:ℝ) := by
  simp [capacity,fund,denom,Fin.sum_univ_eq_sum_range]

end Row

theorem Block.capacity (s : Block d) (hd : 2 ≤ d) :
    (∑ i, (s.row i).capacity 0) / (d : ℝ) ≤ reserve s.initial := by
  have h := s.potential hd
  simp_rw [Row.capacity_start]
  rw [← sum_div, ← mul_sum, div_div, ← sq]
  simpa only [reserve, mul_div_assoc] using
    mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 99 by norm_num)

#print axioms Block.capacity
end
end CriticalCounting.Threshold

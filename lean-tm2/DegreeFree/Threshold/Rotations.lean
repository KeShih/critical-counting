import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Averaging a pair of slots

Ranks in the paper start at one. For each fixed slot its rank, as the starting
point ranges over a cycle, is a permutation of 1,…,d. The two ranks need not
be independent. The proof uses only their uniform marginals.
-/

namespace CriticalCounting.Threshold
open Finset
noncomputable section

def loss (t x : ℝ) := max (t - x) 0

def rank {d : ℕ} (i : Fin d) : ℝ := (i.val : ℝ) + 1

def coeff (D x : ℝ) := (83 * x - 17 * D) / 33

def credit (D x : ℝ) := 5 / 8 * coeff D x - loss (D / 4) x

private lemma loss_step (x : ℝ) :
    2 * max x 0 ≤ (max (x + 1/2) 0)^2 - (max (x - 1/2) 0)^2 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_right (show x - 1/2 ≤ 0 by linarith)]
    nlinarith [sq_nonneg (max (x + 1/2) 0)]
  rw [max_eq_left h, max_eq_left (show 0 ≤ x + 1/2 by linarith)]
  rcases le_total (x - 1/2) 0 with h' | h'
  · rw [max_eq_right h']
    nlinarith [sq_nonneg (x - 1/2)]
  rw [max_eq_left h']
  nlinarith

/-- Discrete midpoint bound, including the last interval cut by the kink. -/
theorem sum_loss (d : ℕ) (t : ℝ) :
    2 * ∑ i : Fin d, loss t (rank i) ≤ (t - 1/2)^2 := by
  let f (i : ℕ) := -(max (t - i - 1/2) 0)^2
  have b (i : ℕ) : 2 * loss t (i + 1) ≤ f (i + 1) - f i := by
    have hs := loss_step (t - (i + 1))
    rw [show t - (↑i + 1) + 1/2 = t - i - 1/2 by ring] at hs
    unfold f loss
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  change 2 * ∑ i : Fin d, (fun j : ℕ => loss t (j + 1)) i.val ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => loss t (j + 1)), mul_sum]
  refine le_trans (sum_le_sum fun i _ => b i) ?_
  rw [sum_range_sub]
  simp only [f, Nat.cast_zero, sub_zero]
  have hp : (max (t - 1/2) 0)^2 ≤ (t - 1/2)^2 := by
    rcases le_total (t - 1/2) 0 with h | h
    · rw [max_eq_right h]
      simpa using sq_nonneg (t - 1/2)
    rw [max_eq_left h]
  linarith [sq_nonneg (max (t - (d : ℝ) - 1/2) 0)]

variable {d : ℕ}

theorem pair_loss (p q : Equiv.Perm (Fin d)) (t : ℝ) :
    (∑ i, loss t (min (rank (p i)) (rank (q i)))) ≤ (t - 1/2)^2 := by
  have h (x y : ℝ) : loss t (min x y) ≤ loss t x + loss t y := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy]
      exact le_add_of_nonneg_right (le_max_right _ _)
    rw [min_eq_right hyx]
    exact le_add_of_nonneg_left (le_max_right _ _)
  refine le_trans (sum_le_sum fun i _ => h (rank (p i)) (rank (q i))) ?_
  rw [sum_add_distrib, Equiv.sum_comp p (fun i => loss t (rank i)),
    Equiv.sum_comp q (fun i => loss t (rank i)), ← two_mul]
  exact sum_loss d t

/-- The contribution of a pair, summed over *all* cyclic starts, is nonnegative. -/
theorem pair_credit (p q : Equiv.Perm (Fin d)) (hd : 2 ≤ d) :
    0 ≤ ∑ i, credit (d + 1) (min (rank (p i)) (rank (q i))) := by
  let D := (d : ℝ) + 1
  let y := fun i => min (rank (p i)) (rank (q i))
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hy : (d : ℝ) * D / 4 ≤ ∑ i, y i := by
    have low : (∑ i, (D/2 - y i)) ≤ (D/2 - 1/2)^2 :=
      le_trans (sum_le_sum fun i _ => le_max_left _ (0 : ℝ)) (pair_loss p q (D/2))
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at low
    dsimp only [D] at low ⊢
    nlinarith
  have hl : (∑ i, loss (D/4) (y i)) ≤ (D/4 - 1/2)^2 := pair_loss p q _
  change 0 ≤ ∑ i, (5/8 * ((83 * y i - 17 * D) / 33) - loss (D/4) (y i))
  simp only [div_eq_mul_inv] at hy hl ⊢
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [D] at hy hl ⊢
  nlinarith [sq_nonneg (d : ℝ)]

end
end CriticalCounting.Threshold

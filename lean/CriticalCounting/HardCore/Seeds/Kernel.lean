import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
# Finite time-inhomogeneous Markov kernels

Paper (*Critical Ising and Hard-Core Counting: compact self-contained proof*), §2, "Forecast
estimate": "Quantile partitions refined over all possible endpoint pairs give polynomial-size
rational alphabets by Markov transition powers", and Appendix E, "Independent midpoint
coordinates": "Conditional midpoint probabilities are products of the two half-transition
probabilities divided by the full transition probability ... by Markov matrix products."

This file provides the finite Markov-chain bookkeeping used by the seed construction.

* `kprod Q a n x y`: the `n`-step transition probability `(Q_a Q_{a+1} ⋯ Q_{a+n-1})(x, y)` of
  the time-inhomogeneous chain with step kernels `Q i` (the "Markov matrix products").
* `pathW Q a n p = ∏_{i<n} Q_{a+i}(p(a+i), p(a+i+1))`: the weight of the path `p` on the time
  window `[a, a+n]`.

## Main results

* `kprod_add` (Chapman–Kolmogorov): `K_a^{n+k}(x, y) = Σ_z K_a^n(x, z) K_{a+n}^k(z, y)`.
* `kprod_nonneg`, `sum_kprod` (rows sum to one for stochastic steps).
* `pathW_le_kprod`: a path weight is at most the transition probability between its endpoints.
* `pathW_add`: path weights split over adjacent windows.

## Deviations

Kernels are real matrices (the paper's are rational); no bit-length statement is formalized.
-/

open Finset

set_option linter.unusedSectionVars false

namespace CriticalCounting.Seeds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The `n`-step transition kernel from time `a`: `Q_a Q_{a+1} ⋯ Q_{a+n-1}`. -/
def kprod (Q : ℕ → α → α → ℝ) (a : ℕ) : ℕ → α → α → ℝ
  | 0 => fun x y => if x = y then 1 else 0
  | n + 1 => fun x y => ∑ z, kprod Q a n x z * Q (a + n) z y

/-- The weight `∏_{i<n} Q_{a+i}(p(a+i), p(a+i+1))` of a path `p : ℕ → α` on `[a, a+n]`. -/
def pathW (Q : ℕ → α → α → ℝ) (a n : ℕ) (p : ℕ → α) : ℝ :=
  ∏ i ∈ range n, Q (a + i) (p (a + i)) (p (a + i + 1))

variable {Q : ℕ → α → α → ℝ}

lemma kprod_zero (a : ℕ) (x y : α) : kprod Q a 0 x y = if x = y then 1 else 0 := rfl

lemma kprod_succ (a n : ℕ) (x y : α) :
    kprod Q a (n + 1) x y = ∑ z, kprod Q a n x z * Q (a + n) z y := rfl

lemma kprod_one (a : ℕ) (x y : α) : kprod Q a 1 x y = Q a x y := by
  simp [kprod_succ, kprod_zero]

lemma kprod_nonneg (hQ : ∀ i x y, 0 ≤ Q i x y) (a : ℕ) :
    ∀ n x y, 0 ≤ kprod Q a n x y := by
  intro n
  induction n with
  | zero => intro x y; rw [kprod_zero]; split_ifs <;> norm_num
  | succ n ih =>
    intro x y
    rw [kprod_succ]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hQ _ z y)

lemma sum_kprod (hQ1 : ∀ i x, ∑ y, Q i x y = 1) (a : ℕ) :
    ∀ n x, ∑ y, kprod Q a n x y = 1 := by
  intro n
  induction n with
  | zero => intro x; simp [kprod_zero]
  | succ n ih =>
    intro x
    simp only [kprod_succ]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hQ1, mul_one]
    exact ih x

/-- **Chapman–Kolmogorov.** -/
lemma kprod_add (a n : ℕ) : ∀ k (x y : α),
    kprod Q a (n + k) x y = ∑ z, kprod Q a n x z * kprod Q (a + n) k z y := by
  intro k
  induction k with
  | zero =>
    intro x y
    simp [kprod_zero]
  | succ k ih =>
    intro x y
    rw [← add_assoc, kprod_succ]
    simp only [kprod_succ, ih, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
    rw [show a + (n + k) = a + n + k by omega]
    ring

lemma pathW_zero (a : ℕ) (p : ℕ → α) : pathW Q a 0 p = 1 := by simp [pathW]

lemma pathW_succ (a n : ℕ) (p : ℕ → α) :
    pathW Q a (n + 1) p = pathW Q a n p * Q (a + n) (p (a + n)) (p (a + n + 1)) := by
  simp [pathW, Finset.prod_range_succ]

lemma pathW_nonneg (hQ : ∀ i x y, 0 ≤ Q i x y) (a n : ℕ) (p : ℕ → α) : 0 ≤ pathW Q a n p :=
  Finset.prod_nonneg fun _ _ => hQ _ _ _

/-- Path weights split over adjacent windows. -/
lemma pathW_add (a n k : ℕ) (p : ℕ → α) :
    pathW Q a (n + k) p = pathW Q a n p * pathW Q (a + n) k p := by
  unfold pathW
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show a + (n + i) = a + n + i by omega]

/-- A path weight is at most the transition probability between its endpoints. -/
lemma pathW_le_kprod (hQ : ∀ i x y, 0 ≤ Q i x y) (a : ℕ) (p : ℕ → α) :
    ∀ n, pathW Q a n p ≤ kprod Q a n (p a) (p (a + n)) := by
  intro n
  induction n with
  | zero => simp [pathW_zero, kprod_zero]
  | succ n ih =>
    rw [pathW_succ, kprod_succ, show a + (n + 1) = a + n + 1 by omega]
    calc pathW Q a n p * Q (a + n) (p (a + n)) (p (a + n + 1))
        ≤ kprod Q a n (p a) (p (a + n)) * Q (a + n) (p (a + n)) (p (a + n + 1)) :=
          mul_le_mul_of_nonneg_right ih (hQ _ _ _)
      _ ≤ ∑ z, kprod Q a n (p a) z * Q (a + n) z (p (a + n + 1)) :=
          Finset.single_le_sum (f := fun z => kprod Q a n (p a) z * Q (a + n) z (p (a + n + 1)))
            (fun z _ => mul_nonneg (kprod_nonneg hQ a n _ _) (hQ _ _ _)) (Finset.mem_univ _)

end CriticalCounting.Seeds

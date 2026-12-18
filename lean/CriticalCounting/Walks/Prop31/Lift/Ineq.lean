import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Walks Prop 3.1, lane L6: elementary inequalities for weighted finite sums

Helpers for blueprint B2 S6.6: weighted Minkowski ("Minkowski in `ℓ²(𝒫, P) ⊗ ℋ_s`") and
Cauchy–Schwarz for complex finite sums. No paper content.
-/

noncomputable section

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

variable {X κ : Type*}

/-- Triangle inequality for a weighted `ℓ²` seminorm on a finite set. -/
lemma wnorm_add_le (S : Finset X) (w : X → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (y z : X → ℂ) :
    √(∑ i ∈ S, w i * ‖y i + z i‖ ^ 2)
      ≤ √(∑ i ∈ S, w i * ‖y i‖ ^ 2) + √(∑ i ∈ S, w i * ‖z i‖ ^ 2) := by
  set A := ∑ i ∈ S, w i * ‖y i‖ ^ 2
  set B := ∑ i ∈ S, w i * ‖z i‖ ^ 2
  have hA : 0 ≤ A := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hB : 0 ≤ B := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hcs : ∑ i ∈ S, w i * (‖y i‖ * ‖z i‖) ≤ √A * √B := by
    have := Real.sum_mul_le_sqrt_mul_sqrt S (fun i => √(w i) * ‖y i‖) (fun i => √(w i) * ‖z i‖)
    have e1 : ∀ i ∈ S, (√(w i) * ‖y i‖) * (√(w i) * ‖z i‖) = w i * (‖y i‖ * ‖z i‖) := by
      intro i hi
      rw [show (√(w i) * ‖y i‖) * (√(w i) * ‖z i‖) = (√(w i) * √(w i)) * (‖y i‖ * ‖z i‖) by ring,
        Real.mul_self_sqrt (hw i hi)]
    have e2 : ∀ (v : X → ℂ), ∀ i ∈ S, (√(w i) * ‖v i‖) ^ 2 = w i * ‖v i‖ ^ 2 := by
      intro v i hi; rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rw [sum_congr rfl e1, sum_congr rfl (e2 y), sum_congr rfl (e2 z)] at this
    exact this
  have key : ∑ i ∈ S, w i * ‖y i + z i‖ ^ 2 ≤ (√A + √B) ^ 2 := by
    calc ∑ i ∈ S, w i * ‖y i + z i‖ ^ 2
        ≤ ∑ i ∈ S, (w i * ‖y i‖ ^ 2 + w i * ‖z i‖ ^ 2 + 2 * (w i * (‖y i‖ * ‖z i‖))) := by
          refine sum_le_sum fun i hi => ?_
          have h1 : ‖y i + z i‖ ≤ ‖y i‖ + ‖z i‖ := norm_add_le _ _
          have h2 : ‖y i + z i‖ ^ 2 ≤ (‖y i‖ + ‖z i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [hw i hi]
      _ = A + B + 2 * ∑ i ∈ S, w i * (‖y i‖ * ‖z i‖) := by
          rw [sum_add_distrib, sum_add_distrib, mul_sum]
      _ ≤ A + B + 2 * (√A * √B) := by linarith
      _ = (√A + √B) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  calc √(∑ i ∈ S, w i * ‖y i + z i‖ ^ 2) ≤ √((√A + √B) ^ 2) := Real.sqrt_le_sqrt key
    _ = √A + √B := Real.sqrt_sq (by positivity)

/-- Minkowski for finite sums of vectors in a weighted `ℓ²` seminorm. -/
lemma wnorm_sum_le [DecidableEq κ] (S : Finset X) (w : X → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (K : Finset κ) (x : κ → X → ℂ) :
    √(∑ i ∈ S, w i * ‖∑ k ∈ K, x k i‖ ^ 2) ≤ ∑ k ∈ K, √(∑ i ∈ S, w i * ‖x k i‖ ^ 2) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert k K hk ih =>
    simp only [sum_insert hk]
    exact (wnorm_add_le S w hw (x k) (fun i => ∑ k ∈ K, x k i)).trans (by linarith)

/-- Squared Minkowski with per-term bounds `≤ b_k² B`. -/
lemma minkowski_sq [DecidableEq κ] (S : Finset X) (w : X → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (K : Finset κ) (x : κ → X → ℂ) (b : κ → ℝ) (hb : ∀ k ∈ K, 0 ≤ b k) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ k ∈ K, ∑ i ∈ S, w i * ‖x k i‖ ^ 2 ≤ b k ^ 2 * B) :
    ∑ i ∈ S, w i * ‖∑ k ∈ K, x k i‖ ^ 2 ≤ (∑ k ∈ K, b k) ^ 2 * B := by
  have h0 : 0 ≤ ∑ i ∈ S, w i * ‖∑ k ∈ K, x k i‖ ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have h1 := wnorm_sum_le S w hw K x
  have h2 : ∑ k ∈ K, √(∑ i ∈ S, w i * ‖x k i‖ ^ 2) ≤ (∑ k ∈ K, b k) * √B := by
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    calc √(∑ i ∈ S, w i * ‖x k i‖ ^ 2) ≤ √(b k ^ 2 * B) := Real.sqrt_le_sqrt (h k hk)
      _ = b k * √B := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hb k hk)]
  have h3 := h1.trans h2
  have hs : 0 ≤ ∑ k ∈ K, b k := sum_nonneg hb
  calc ∑ i ∈ S, w i * ‖∑ k ∈ K, x k i‖ ^ 2 = (√(∑ i ∈ S, w i * ‖∑ k ∈ K, x k i‖ ^ 2)) ^ 2 :=
        (Real.sq_sqrt h0).symm
    _ ≤ ((∑ k ∈ K, b k) * √B) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    _ = (∑ k ∈ K, b k) ^ 2 * B := by rw [mul_pow, Real.sq_sqrt hB]

/-- `‖Σ_{i ∈ S} z_i‖² ≤ |S| Σ ‖z_i‖²`. -/
lemma norm_sum_sq_le_card (S : Finset X) (z : X → ℂ) :
    ‖∑ i ∈ S, z i‖ ^ 2 ≤ S.card * ∑ i ∈ S, ‖z i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S z) 2).trans (sq_sum_le_card_mul_sum_sq ..)

/-- Weighted Cauchy–Schwarz: `‖Σ w X Y‖² ≤ (Σ w ‖X‖²)(Σ w ‖Y‖²)` for `w ≥ 0`. -/
lemma norm_wsum_sq_le (S : Finset X) (w : X → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (x y : X → ℂ) :
    ‖∑ i ∈ S, (w i : ℂ) * x i * y i‖ ^ 2
      ≤ (∑ i ∈ S, w i * ‖x i‖ ^ 2) * ∑ i ∈ S, w i * ‖y i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ S, (w i : ℂ) * x i * y i‖ ≤ ∑ i ∈ S, w i * ‖x i‖ * ‖y i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i hi => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) fun i hi => le_of_eq ?_
  ring

end CriticalCounting.Walks.Prop31.Lift

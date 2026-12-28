import CritFPTAS.Basic

/-!
# The sibling identity (1) and the corrections of `proof/scale.md` §1

With `a_k` the order-averaged log vacancy at position `k` (`0 ≤ k < d`) and `m = d⁻¹ ∑ a_k`, the
expected sum over earlier positions of a uniformly chosen position is `d⁻¹ ∑_k (d-1-k) a_k`, so
`2g = 2 E∑_{j<i} x_j - (d-1)m = d⁻¹ ∑_k (d-1-2k) a_k`. Identity (1) rewrites this by summation by
parts as `-d⁻¹ ∑_{k ≤ d-2} (k+1)(d-1-k)(a_{k+1} - a_k)`; the coefficients sum to `(d²-1)d/6`
(i.e. `(d²-1)/6` after the factor `d⁻¹`). The corrections `b = (3-d)/4`, `b^∨ = -(d+1)/4` give the
displayed means `((d+1)/4)(x+m) ± g`.
-/

namespace CritFPTAS

open Finset

private lemma scaleSums_pad (d : ℕ) (a : ℕ → ℝ) :
    ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) * (a (k + 1) - a k) =
      ∑ k ∈ range d, ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) * (a (k + 1) - a k) := by
  cases d with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, sum_range_succ]
    push_cast
    ring

private lemma scaleSums_telescope (d : ℕ) (a : ℕ → ℝ) :
    ∑ k ∈ range d, ((k : ℝ) + 1) * (a (k + 1) - a k) =
      (d : ℝ) * a d - ∑ k ∈ range d, a k := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    push_cast
    ring

private lemma scaleSums_sum_succ (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- Summation by parts behind identity (1). -/
theorem sibling_identity (d : ℕ) (a : ℕ → ℝ) :
    ∑ k ∈ range d, ((d : ℝ) - 1 - 2 * k) * a k =
      -∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) * (a (k + 1) - a k) := by
  rw [scaleSums_pad]
  induction d with
  | zero => simp
  | succ n ih =>
    have hL : ∑ k ∈ range (n + 1), (((n + 1 : ℕ) : ℝ) - 1 - 2 * k) * a k =
        ∑ k ∈ range n, ((n : ℝ) - 1 - 2 * k) * a k + ∑ k ∈ range n, a k - (n : ℝ) * a n := by
      rw [sum_range_succ, ← sum_add_distrib]
      have : ∑ k ∈ range n, (((n + 1 : ℕ) : ℝ) - 1 - 2 * k) * a k =
          ∑ k ∈ range n, (((n : ℝ) - 1 - 2 * k) * a k + a k) :=
        sum_congr rfl (fun k _ => by push_cast; ring)
      rw [this]
      push_cast
      ring
    have hR : ∑ k ∈ range (n + 1), ((k : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) - 1 - k) * (a (k + 1) - a k) =
        ∑ k ∈ range n, ((k : ℝ) + 1) * ((n : ℝ) - 1 - k) * (a (k + 1) - a k) +
          ∑ k ∈ range n, ((k : ℝ) + 1) * (a (k + 1) - a k) := by
      rw [sum_range_succ, ← sum_add_distrib]
      have : ∑ k ∈ range n, ((k : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) - 1 - k) * (a (k + 1) - a k) =
          ∑ k ∈ range n, (((k : ℝ) + 1) * ((n : ℝ) - 1 - k) * (a (k + 1) - a k) +
            ((k : ℝ) + 1) * (a (k + 1) - a k)) :=
        sum_congr rfl (fun k _ => by push_cast; ring)
      rw [this]
      push_cast
      ring
    rw [hL, hR, ih, scaleSums_telescope]
    ring

/-- `E ∑_{j<i} x_j` for a uniform position `i`: `d⁻¹ ∑_i ∑_{k<i} a_k = d⁻¹ ∑_k (d-1-k) a_k`. -/
theorem earlier_sum (d : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ range d, ∑ k ∈ range i, a k = ∑ k ∈ range d, ((d : ℝ) - 1 - k) * a k := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, ← sum_add_distrib]
    have : ∑ k ∈ range n, (((n + 1 : ℕ) : ℝ) - 1 - k) * a k =
        ∑ k ∈ range n, (((n : ℝ) - 1 - k) * a k + a k) :=
      sum_congr rfl (fun k _ => by push_cast; ring)
    rw [this]
    push_cast
    ring

/-- The coefficients of (1) sum to `(d-1)d(d+1)/6`. -/
theorem sibling_coeff_sum (d : ℕ) :
    ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) = ((d : ℝ) - 1) * d * (d + 1) / 6 := by
  cases d with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    push_cast
    induction n with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have : ∑ k ∈ range m, ((k : ℝ) + 1) * ((((m + 1 : ℕ) : ℝ) + 1) - 1 - k) =
          ∑ k ∈ range m, (((k : ℝ) + 1) * (((m : ℝ) + 1) - 1 - k) + ((k : ℝ) + 1)) :=
        sum_congr rfl (fun k _ => by push_cast; ring)
      rw [this, sum_add_distrib, ih, scaleSums_sum_succ]
      push_cast
      ring

/-- The primal correction `b = (3-d)/4`: `x + (g + (d-1)m/2) + b(m - x) = ((d+1)/4)(x+m) + g`. -/
theorem primal_correction (d x m g : ℝ) :
    x + (g + (d - 1) * m / 2) + (3 - d) / 4 * (m - x) = (d + 1) / 4 * (x + m) + g := by
  ring

/-- The adjoint correction `b^∨ = -(d+1)/4`:
`(d m - (g + (d-1)m/2)) + b^∨(m - x) = ((d+1)/4)(x+m) - g`. -/
theorem adjoint_correction (d x m g : ℝ) :
    (d * m - (g + (d - 1) * m / 2)) + (-(d + 1) / 4) * (m - x) = (d + 1) / 4 * (x + m) - g := by
  ring

end CritFPTAS

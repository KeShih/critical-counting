import CriticalCounting.Threshold.Moment

/-!
# From the moment estimate to the tolerance of an insertion

Young's inequality at exponents 3/2 and 3 lets us keep the constants
rational. It plays the role of the two applications of Hölder in Section 4.
We write w for the square root of the prefix multiplier.
-/

namespace CriticalCounting.Threshold
open Finset

private lemma young (w z r : ℝ) (hw : 0 ≤ w) (hz : 0 ≤ z) (hr : 0 ≤ r) :
    3*r^2*(w^2*z) ≤ 2*r^3*w^3 + z^3 := by
  linarith only [mul_nonneg (sq_nonneg (r*w - z)) (show 0 ≤ 2*r*w + z by positivity)]

/-- For nonnegative weights there is no need to normalize the distribution.
The index set may consist of pairs (history, scan), or of terminal histories. -/
theorem weighted_error {ι : Type} [Fintype ι] (μ w z : ι → ℝ) (L u : ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (hL : 0 < L) (hu : 0 < u)
    (hm : ∑ i, μ i * w i ^ 3 ≤ 100 * L)
    (he : ∑ i, μ i * z i ^ 3 ≤ 2 * L * (u / (32 * L))^3) :
    ∑ i, μ i * (w i ^ 2 * z i) ≤ u := by
  let r := u / (128 * L)
  have hr : 0 < r := by unfold r; positivity
  have h : 3*r^2 * ∑ i, μ i * (w i ^ 2 * z i) ≤
      2*r^3 * ∑ i, μ i * w i ^ 3 + ∑ i, μ i * z i ^ 3 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (young (w i) (z i) r (hw i) (hz i) hr.le) (hμ i)]
  apply le_of_mul_le_mul_left _ (show 0 < 3*r^2 by positivity)
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*r^3)) he).trans ?_)
  have hr' : u = 128 * L * r := by unfold r; field_simp
  have hdiv : u / (32 * L) = 4 * r := by unfold r; field_simp; ring
  rw [hdiv, hr']
  linarith only [show 0 ≤ L * r^3 by positivity]

/-- The local cap turns the accumulated square error into the cubic estimate. -/
theorem scan_error {ι : Type} [Fintype ι] (μ w z : ι → ℝ) (L u η : ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 2)
    (hL : 0 < L) (hu : 0 < u)
    (hm : ∑ i, μ i * w i ^ 3 ≤ 100 * L)
    (he : ∑ i, μ i * z i ^ 2 ≤ L * η^2)
    (hη : η^2 ≤ (u / (32 * L))^3) :
    ∑ i, μ i * (w i ^ 2 * z i) ≤ u := by
  apply weighted_error μ w z L u hμ hw (fun i => (hz i).1) hL hu hm
  calc
    _ ≤ 2 * ∑ i, μ i * z i ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (hz i).2
        (mul_nonneg (hμ i) (sq_nonneg (z i)))]
    _ ≤ 2 * L * (u / (32 * L))^3 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hη hL.le)) (by norm_num)

/-- The omitted child has error at most one and only matters on survival. -/
theorem tail_error {ι : Type} [Fintype ι] (μ w : ι → ℝ) (live : Finset ι)
    (u : ℝ) (hμ : ∀ i, 0 ≤ μ i) (hw : ∀ i, 0 ≤ w i) (hu : 0 < u)
    (hm : ∑ i, μ i * w i ^ 3 ≤ 100)
    (he : ∑ i ∈ live, μ i ≤ (u / 32)^3) :
    ∑ i ∈ live, μ i * w i ^ 2 ≤ u := by
  classical
  have h := weighted_error μ w (fun i => if i ∈ live then 1 else 0) 1 u hμ hw
    (fun i => by split <;> norm_num) one_pos hu (by simpa using hm)
  simp only [ite_pow, one_pow, zero_pow (by decide : 3 ≠ 0), mul_ite, mul_one, mul_zero,
    sum_ite_mem, univ_inter] at h
  apply h
  linarith only [he, show 0 ≤ (u/32)^3 by positivity]

theorem precision {a b u L : ℝ}
    (h : max (a^2) (b^2) ≤ 1/4 * (u / (32 * L))^3) :
    (a + b)^2 ≤ (u / (32 * L))^3 := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  nlinarith only [h₁, h₂, sq_nonneg (a - b)]

/-- The integer truncation formula, expressed without real logarithms. -/
theorem depth_suffices (n k : ℕ) {u : ℝ} (hu : 0 < u) (hk : 32/u ≤ (2:ℝ)^k) :
    (2:ℝ)^n / 2^(n+3*k) ≤ (u/32)^3 := by
  rw [pow_add, Nat.mul_comm 3 k, pow_mul]
  have hx : 1 / (2 : ℝ)^k ≤ u / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(div_le_iff₀ hu).mp hk]
  calc
    _ = (1 / (2:ℝ)^k)^3 := by field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hx _

end CriticalCounting.Threshold

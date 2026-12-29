import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Deterministic averaging of finite vectors (Appendix A, (Tape 1))

This file formalizes the paragraph "Averaging finite vectors" of Appendix A
("Deterministic integration of tapes") of *Critical Ising and Hard-Core Counting:
compact self-contained proof*:

> Suppose `‖g_c‖ ≤ C` in a Hilbert space, `c` has finite law `α`, and the Gram matrix is
> known within `ζ` entrywise. Put `ḡ = ∑_c α(c) g_c`. Greedily choose `M` representatives,
> with repetition, minimizing the next squared norm of the centered sum
> `S_j = ∑_{i ≤ j} (g_{c_i} - ḡ)`. An `α`-draw would increase that square in expectation by
> at most `4C²`, since the cross term has mean zero. In comparing candidates, the old square
> cancels, and the approximate Gram changes each comparison by `O((j + 1)ζ)`, also for entries
> involving `ḡ` by averaging. Consequently
> `‖M⁻¹ ∑_{i=1}^M g_{c_i} - ḡ‖ = O_C(M^{-1/2} + √ζ)`.   (Tape 1)

and the analogous greedy device of Section 2 ("the squared norm of the sum increases by at
most `4D + 2` per step").

## The algorithm

Choices are indexed from `0`: `c 0, c 1, …`, and `S_j = ∑_{i < j} (g (c i) - ḡ)` is the
centered sum of the first `j` choices (`centeredSum`). Expanding the square,
`‖S_j + (g x - ḡ)‖² = ‖S_j - ḡ‖² + Φ_j(x)` (`norm_sq_step_eq`), where the old square does not
depend on the candidate `x` and

`Φ_j(x) = 2 ∑_{i<j} G(c_i, x) - 2 (j+1) ∑_b α(b) G(b, x) + G(x, x)`,  `G(a, b) = ⟪g a, g b⟫`,

only needs Gram entries. The algorithm replaces `G` by an approximate Gram `K` (`approxPhi`)
and at step `j` picks any minimizer of `x ↦ approxPhi K α c j x` (`IsGreedy`). It reads only
`K` and `α`, never the vectors `g`. `greedySeq` is a concrete such sequence, built by
structural recursion on the list of previous choices; the minimizer is selected by
`Classical.choose`, the only noncomputable step (comparisons of real numbers are not
computable in Lean). An executable version with rational `K`, `α` and index type
`Fin (n+1)` is in `CriticalCounting.Integration.GreedyRat` (`qSeq`, `qSeq_norm_mean_sub_le`).
The paper indexes `S_j = ∑_{i ≤ j}` from `1`; here the index is shifted to start at `0`.

## Main results

* `norm_sq_centeredSum_le_of_near_min` (step (i)): if every choice is within `η_j` of
  minimizing the next squared norm, then `‖S_M‖² ≤ ∑_{j<M} (C² + η_j)`.
* `IsGreedy.near_min` (step (ii)): the approximate-Gram greedy has `η_j = 2(4j+3)ζ`.
* `IsGreedy.norm_mean_sub_le` (step (iii), (Tape 1)): for `M ≥ 1`,
  `‖M⁻¹ ∑_{i<M} g (c i) - ḡ‖ ≤ C / √M + √(6ζ)`;
  `IsGreedy.norm_mean_sub_le'` states the weaker `2C / √M + √(6ζ)`.
* `greedySeq_isGreedy`, `greedySeq_norm_mean_sub_le`: the constructed sequence.
* `norm_sq_sum_le_of_inner_le`, `norm_mean_le_of_inner_le`: the Section 2 variant (only the
  linear form is minimized, up to additive error `ε`): `‖∑_{i<M} u_i‖² ≤ M (B + 2ε)` if
  `‖u_j‖² ≤ B` and `⟪∑_{i<j} u_i, u_j⟫ ≤ ε`, so the mean has norm `≤ √((B + 2ε)/M)`.

## Deviations from the paper

* Explicit constants replace `O(·)`: the per-step comparison error is `(4j+3)ζ` (so
  `η_j = 2(4j+3)ζ`), and `c₀ = 6` in `√(c₀ ζ)`.
* The paper's per-step increase `4C²` (from `‖g_c - ḡ‖ ≤ 2C`) is sharpened to `C²` via the
  variance identity `∑_c α(c) ‖g_c - ḡ‖² = ∑_c α(c) ‖g_c‖² - ‖ḡ‖² ≤ C²`; hence the final
  bound has `C / √M` in place of `2C / √M`. The paper's form is also stated.
* `H` is any real inner product space (completeness is not used). A direct sum of finitely
  many objectives is covered by taking `H` to be the `L²` product
  (e.g. `WithLp 2 (H₁ × H₂)`), as the paper prescribes.
-/

open Finset
open scoped InnerProductSpace

namespace CriticalCounting.Integration

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Definitions -/

/-- The weighted mean `ḡ = ∑_c α(c) g_c`. -/
def wmean (α : ι → ℝ) (g : ι → H) : H := ∑ c, α c • g c

/-- The centered partial sum `S_j = ∑_{i < j} (g (c i) - ḡ)` of the first `j` choices. -/
def centeredSum (α : ι → ℝ) (g : ι → H) (c : ℕ → ι) (j : ℕ) : H :=
  ∑ i ∈ range j, (g (c i) - wmean α g)

/-- The comparison quantity used at step `j` for candidate `x`, computed from a (possibly
approximate) Gram matrix `K`:
`2 ∑_{i<j} K(c_i, x) - 2 (j+1) ∑_b α(b) K(b, x) + K(x, x)`.
It only depends on the previous choices `c 0, …, c (j-1)`. -/
def approxPhi (K : ι → ι → ℝ) (α : ι → ℝ) (c : ℕ → ι) (j : ℕ) (x : ι) : ℝ :=
  2 * ∑ i ∈ range j, K (c i) x - 2 * ((j : ℝ) + 1) * ∑ b, α b * K b x + K x x

/-- The exact Gram matrix `G(a, b) = ⟪g a, g b⟫`. -/
def gram (g : ι → H) (a b : ι) : ℝ := ⟪g a, g b⟫_ℝ

/-- The greedy rule: at every step `j` the choice `c j` minimizes the approximate comparison
quantity `approxPhi K α c j` over all candidates. -/
def IsGreedy (K : ι → ι → ℝ) (α : ι → ℝ) (c : ℕ → ι) : Prop :=
  ∀ j x, approxPhi K α c j (c j) ≤ approxPhi K α c j x

/-! ### Step (i): the averaging argument with exact comparisons -/

section Averaging

variable {α : ι → ℝ} {g : ι → H}

/-- Weighted-average identity: `∑_c α(c) ‖v + g_c‖² = ‖v + ḡ‖² + (∑_c α(c) ‖g_c‖² - ‖ḡ‖²)`. -/
theorem sum_weight_norm_sq_add (hα1 : ∑ c, α c = 1) (v : H) :
    ∑ c, α c * ‖v + g c‖ ^ 2 =
      ‖v + wmean α g‖ ^ 2 + (∑ c, α c * ‖g c‖ ^ 2 - ‖wmean α g‖ ^ 2) := by
  have h1 : ⟪v, wmean α g⟫_ℝ = ∑ c, α c * ⟪v, g c⟫_ℝ := by
    simp [wmean, inner_sum, real_inner_smul_right]
  calc ∑ c, α c * ‖v + g c‖ ^ 2
      = ∑ c, (α c * ‖v‖ ^ 2 + 2 * (α c * ⟪v, g c⟫_ℝ) + α c * ‖g c‖ ^ 2) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [norm_add_sq_real]; ring
    _ = (∑ c, α c) * ‖v‖ ^ 2 + 2 * ∑ c, α c * ⟪v, g c⟫_ℝ + ∑ c, α c * ‖g c‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul]
    _ = ‖v + wmean α g‖ ^ 2 + (∑ c, α c * ‖g c‖ ^ 2 - ‖wmean α g‖ ^ 2) := by
        rw [hα1, ← h1, norm_add_sq_real]; ring

/-- The variance bound `∑_c α(c) ‖g_c‖² - ‖ḡ‖² ≤ C²`. -/
theorem variance_le {C : ℝ} (hα0 : ∀ c, 0 ≤ α c) (hα1 : ∑ c, α c = 1)
    (hg : ∀ c, ‖g c‖ ≤ C) :
    ∑ c, α c * ‖g c‖ ^ 2 - ‖wmean α g‖ ^ 2 ≤ C ^ 2 := by
  have h : ∑ c, α c * ‖g c‖ ^ 2 ≤ ∑ c, α c * C ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg c) 2) (hα0 c)
  rw [← Finset.sum_mul, hα1, one_mul] at h
  nlinarith [sq_nonneg ‖wmean α g‖]

/-- An `α`-draw increases the squared norm of the centered sum by at most `C²` in
expectation (the cross term has mean zero). -/
theorem sum_weight_norm_sq_step_le {C : ℝ} (hα0 : ∀ c, 0 ≤ α c) (hα1 : ∑ c, α c = 1)
    (hg : ∀ c, ‖g c‖ ≤ C) (S : H) :
    ∑ c, α c * ‖S + (g c - wmean α g)‖ ^ 2 ≤ ‖S‖ ^ 2 + C ^ 2 := by
  have h := sum_weight_norm_sq_add (g := g) hα1 (S - wmean α g)
  have e : ∀ c, S + (g c - wmean α g) = (S - wmean α g) + g c := fun c => by abel
  simp only [e, sub_add_cancel] at h ⊢
  rw [h]
  linarith [variance_le hα0 hα1 hg]

theorem centeredSum_succ (α : ι → ℝ) (g : ι → H) (c : ℕ → ι) (j : ℕ) :
    centeredSum α g c (j + 1) = centeredSum α g c j + (g (c j) - wmean α g) := by
  rw [centeredSum, centeredSum, Finset.sum_range_succ]

/-- **Step (i).** If every choice is within `η_j` of minimizing the next squared norm of the
centered sum, then `‖S_M‖² ≤ ∑_{j<M} (C² + η_j)`. -/
theorem norm_sq_centeredSum_le_of_near_min {C : ℝ} (hα0 : ∀ c, 0 ≤ α c)
    (hα1 : ∑ c, α c = 1) (hg : ∀ c, ‖g c‖ ≤ C) (c : ℕ → ι) (η : ℕ → ℝ)
    (hmin : ∀ j x, ‖centeredSum α g c j + (g (c j) - wmean α g)‖ ^ 2 ≤
      ‖centeredSum α g c j + (g x - wmean α g)‖ ^ 2 + η j) (M : ℕ) :
    ‖centeredSum α g c M‖ ^ 2 ≤ ∑ j ∈ range M, (C ^ 2 + η j) := by
  induction M with
  | zero => simp [centeredSum]
  | succ M ih =>
    rw [centeredSum_succ, Finset.sum_range_succ]
    set S := centeredSum α g c M
    have hstep := sum_weight_norm_sq_step_le hα0 hα1 hg S
    have havg : ‖S + (g (c M) - wmean α g)‖ ^ 2 ≤
        ∑ x, α x * ‖S + (g x - wmean α g)‖ ^ 2 + η M := by
      calc ‖S + (g (c M) - wmean α g)‖ ^ 2
          = ∑ x, α x * ‖S + (g (c M) - wmean α g)‖ ^ 2 := by rw [← Finset.sum_mul, hα1, one_mul]
        _ ≤ ∑ x, α x * (‖S + (g x - wmean α g)‖ ^ 2 + η M) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmin M x) (hα0 x)
        _ = ∑ x, α x * ‖S + (g x - wmean α g)‖ ^ 2 + η M := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hα1, one_mul]
    linarith

end Averaging

/-! ### Step (ii): comparisons only need Gram entries, and the approximate greedy -/

section Comparison

variable {α : ι → ℝ} {g : ι → H}

/-- The inner product of the shifted centered sum with a candidate is a Gram expression. -/
theorem inner_centeredSum_sub_wmean (c : ℕ → ι) (j : ℕ) (x : ι) :
    ⟪centeredSum α g c j - wmean α g, g x⟫_ℝ =
      ∑ i ∈ range j, gram g (c i) x - ((j : ℝ) + 1) * ∑ b, α b * gram g b x := by
  have hm : ⟪wmean α g, g x⟫_ℝ = ∑ b, α b * gram g b x := by
    simp [wmean, sum_inner, real_inner_smul_left, gram]
  rw [inner_sub_left, centeredSum, sum_inner, hm]
  simp only [inner_sub_left, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, hm, gram]
  ring

/-- **The old square cancels.** For every candidate `x`,
`‖S_j + (g x - ḡ)‖² = ‖S_j - ḡ‖² + Φ_j(x)`, where `Φ_j = approxPhi (gram g) α c j`
uses only Gram entries and the first term does not depend on `x`. -/
theorem norm_sq_step_eq (c : ℕ → ι) (j : ℕ) (x : ι) :
    ‖centeredSum α g c j + (g x - wmean α g)‖ ^ 2 =
      ‖centeredSum α g c j - wmean α g‖ ^ 2 + approxPhi (gram g) α c j x := by
  have e : centeredSum α g c j + (g x - wmean α g) = (centeredSum α g c j - wmean α g) + g x := by
    abel
  rw [e, norm_add_sq_real, inner_centeredSum_sub_wmean, approxPhi,
    ← real_inner_self_eq_norm_sq (g x)]
  simp only [gram]
  ring

/-- Changing the Gram matrix by at most `ζ` entrywise changes each comparison quantity at
step `j` by at most `(4j + 3) ζ` (entries involving `ḡ` are controlled by averaging). -/
theorem abs_approxPhi_sub_le {K K' : ι → ι → ℝ} {ζ : ℝ} (hα0 : ∀ c, 0 ≤ α c)
    (hα1 : ∑ c, α c = 1) (hK : ∀ a b, |K a b - K' a b| ≤ ζ) (c : ℕ → ι) (j : ℕ) (x : ι) :
    |approxPhi K α c j x - approxPhi K' α c j x| ≤ (4 * j + 3) * ζ := by
  set A := ∑ i ∈ range j, (K (c i) x - K' (c i) x)
  set B := ∑ b, α b * (K b x - K' b x)
  set D := K x x - K' x x
  have hA : |A| ≤ j * ζ := by
    calc |A| ≤ ∑ i ∈ range j, |K (c i) x - K' (c i) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range j, ζ := Finset.sum_le_sum fun i _ => hK _ _
      _ = j * ζ := by simp
  have hB : |B| ≤ ζ := by
    calc |B| ≤ ∑ b, |α b * (K b x - K' b x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, α b * ζ := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_of_nonneg (hα0 b)]
          exact mul_le_mul_of_nonneg_left (hK _ _) (hα0 b)
      _ = ζ := by rw [← Finset.sum_mul, hα1, one_mul]
  have hD : |D| ≤ ζ := hK x x
  have key : approxPhi K α c j x - approxPhi K' α c j x =
      2 * A + (-(2 * ((j : ℝ) + 1)) * B) + D := by
    simp only [A, B, D, approxPhi, Finset.sum_sub_distrib, mul_sub]
    ring
  have hj : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1) := by positivity
  rw [key]
  calc |2 * A + (-(2 * ((j : ℝ) + 1)) * B) + D|
      ≤ |2 * A| + |(-(2 * ((j : ℝ) + 1)) * B)| + |D| := abs_add_three _ _ _
    _ = 2 * |A| + 2 * ((j : ℝ) + 1) * |B| + |D| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hj, abs_two]
    _ ≤ 2 * (j * ζ) + 2 * ((j : ℝ) + 1) * ζ + ζ := by
        gcongr
    _ = (4 * j + 3) * ζ := by ring

/-- **Step (ii).** The approximate-Gram greedy is within `η_j = 2(4j+3)ζ` of minimizing the
next squared norm of the centered sum. -/
theorem IsGreedy.near_min {K : ι → ι → ℝ} {c : ℕ → ι} {ζ : ℝ} (hc : IsGreedy K α c)
    (hα0 : ∀ c, 0 ≤ α c) (hα1 : ∑ c, α c = 1) (hK : ∀ a b, |K a b - ⟪g a, g b⟫_ℝ| ≤ ζ)
    (j : ℕ) (x : ι) :
    ‖centeredSum α g c j + (g (c j) - wmean α g)‖ ^ 2 ≤
      ‖centeredSum α g c j + (g x - wmean α g)‖ ^ 2 + 2 * (4 * j + 3) * ζ := by
  have hK' : ∀ a b, |K a b - gram g a b| ≤ ζ := hK
  have h1 := abs_approxPhi_sub_le hα0 hα1 hK' c j (c j)
  have h2 := abs_approxPhi_sub_le hα0 hα1 hK' c j x
  have h3 := hc j x
  rw [norm_sq_step_eq, norm_sq_step_eq]
  rw [abs_le] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

end Comparison

/-! ### Step (iii): the mean error (Tape 1) -/

section MeanError

variable {α : ι → ℝ} {g : ι → H}

theorem sum_range_step_bound (C ζ : ℝ) (M : ℕ) :
    ∑ j ∈ range M, (C ^ 2 + 2 * (4 * (j : ℝ) + 3) * ζ) =
      M * C ^ 2 + (4 * (M : ℝ) ^ 2 + 2 * M) * ζ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The squared norm of the centered sum after `M` approximate-greedy steps. -/
theorem IsGreedy.norm_sq_centeredSum_le {K : ι → ι → ℝ} {c : ℕ → ι} {C ζ : ℝ}
    (hc : IsGreedy K α c) (hα0 : ∀ c, 0 ≤ α c) (hα1 : ∑ c, α c = 1) (hg : ∀ c, ‖g c‖ ≤ C)
    (hK : ∀ a b, |K a b - ⟪g a, g b⟫_ℝ| ≤ ζ) (M : ℕ) :
    ‖centeredSum α g c M‖ ^ 2 ≤ M * C ^ 2 + (4 * (M : ℝ) ^ 2 + 2 * M) * ζ := by
  rw [← sum_range_step_bound]
  exact norm_sq_centeredSum_le_of_near_min hα0 hα1 hg c (fun j => 2 * (4 * (j : ℝ) + 3) * ζ)
    (hc.near_min hα0 hα1 hK) M

/-- The empirical mean minus `ḡ` is `M⁻¹ S_M`. -/
theorem mean_sub_wmean_eq (α : ι → ℝ) (g : ι → H) (c : ℕ → ι) {M : ℕ} (hM : M ≠ 0) :
    (M : ℝ)⁻¹ • ∑ i ∈ range M, g (c i) - wmean α g = (M : ℝ)⁻¹ • centeredSum α g c M := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [centeredSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hM', one_smul]

/-- **(Tape 1)**, with explicit constants. If `‖g c‖ ≤ C`, `α` is a probability vector, the
approximate Gram `K` is within `ζ` of the true Gram entrywise, and `c` follows the greedy rule
(which reads only `K` and `α`), then for every `M ≥ 1`
`‖M⁻¹ ∑_{i<M} g (c i) - ḡ‖ ≤ C / √M + √(6 ζ)`. -/
theorem IsGreedy.norm_mean_sub_le {K : ι → ι → ℝ} {c : ℕ → ι} {C ζ : ℝ}
    (hc : IsGreedy K α c) (hα0 : ∀ c, 0 ≤ α c) (hα1 : ∑ c, α c = 1) (hg : ∀ c, ‖g c‖ ≤ C)
    (hK : ∀ a b, |K a b - ⟪g a, g b⟫_ℝ| ≤ ζ) {M : ℕ} (hM : 1 ≤ M) :
    ‖(M : ℝ)⁻¹ • ∑ i ∈ range M, g (c i) - wmean α g‖ ≤ C / √(M : ℝ) + √(6 * ζ) := by
  obtain ⟨c₀⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hα1
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg c₀)
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans (hK c₀ c₀)
  have hS := hc.norm_sq_centeredSum_le hα0 hα1 hg hK M
  set S := centeredSum α g c M
  set m := √(M : ℝ) with hm_def
  set s := √(6 * ζ) with hs_def
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hm : 0 < m := Real.sqrt_pos.2 hM0
  have hmM : m ^ 2 = M := Real.sq_sqrt hM0.le
  have hm1 : 1 ≤ m ^ 2 := by rw [hmM]; exact_mod_cast hM
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 6 * ζ := Real.sq_sqrt (by linarith)
  have hSle : ‖S‖ ≤ C * m + m ^ 2 * s := by
    have hrhs : 0 ≤ C * m + m ^ 2 * s := by positivity
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hrhs two_ne_zero).1 ?_
    rw [← hmM] at hS
    have h1 : (4 * (m ^ 2) ^ 2 + 2 * m ^ 2) * ζ ≤ (m ^ 2) ^ 2 * s ^ 2 := by
      rw [hs2]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg m) (sub_nonneg.2 hm1)) hζ]
    have h2 : 0 ≤ 2 * (C * m) * (m ^ 2 * s) := by positivity
    nlinarith
  rw [mean_sub_wmean_eq α g c (by omega), norm_smul, norm_inv, Real.norm_natCast]
  calc (M : ℝ)⁻¹ * ‖S‖ ≤ (M : ℝ)⁻¹ * (C * m + m ^ 2 * s) :=
        mul_le_mul_of_nonneg_left hSle (by positivity)
    _ = C / m + s := by
        rw [← hmM]
        field_simp

/-- **(Tape 1)** in the paper's form `2C / √M + √(6 ζ)` (the `4C²` per-step increase). -/
theorem IsGreedy.norm_mean_sub_le' {K : ι → ι → ℝ} {c : ℕ → ι} {C ζ : ℝ}
    (hc : IsGreedy K α c) (hα0 : ∀ c, 0 ≤ α c) (hα1 : ∑ c, α c = 1) (hg : ∀ c, ‖g c‖ ≤ C)
    (hK : ∀ a b, |K a b - ⟪g a, g b⟫_ℝ| ≤ ζ) {M : ℕ} (hM : 1 ≤ M) :
    ‖(M : ℝ)⁻¹ • ∑ i ∈ range M, g (c i) - wmean α g‖ ≤ 2 * C / √(M : ℝ) + √(6 * ζ) := by
  obtain ⟨c₀⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hα1
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg c₀)
  refine (hc.norm_mean_sub_le hα0 hα1 hg hK hM).trans ?_
  gcongr
  linarith

end MeanError

/-! ### A concrete greedy sequence -/

section Construction

variable [Nonempty ι]

/-- `approxPhi` with the previous choices given as a list. -/
def listPhi (K : ι → ι → ℝ) (α : ι → ℝ) (L : List ι) (x : ι) : ℝ :=
  2 * (L.map fun y => K y x).sum - 2 * ((L.length : ℝ) + 1) * ∑ b, α b * K b x + K x x

/-- One greedy step: a minimizer of the comparison quantity, given the previous choices. -/
noncomputable def greedyChoice (K : ι → ι → ℝ) (α : ι → ℝ) (L : List ι) : ι :=
  Classical.choose (Finset.exists_min_image Finset.univ (listPhi K α L) Finset.univ_nonempty)

theorem greedyChoice_le (K : ι → ι → ℝ) (α : ι → ℝ) (L : List ι) (x : ι) :
    listPhi K α L (greedyChoice K α L) ≤ listPhi K α L x :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (listPhi K α L) Finset.univ_nonempty)).2 x
    (Finset.mem_univ x)

/-- The list of the first `j` greedy choices. -/
noncomputable def greedyPrefix (K : ι → ι → ℝ) (α : ι → ℝ) : ℕ → List ι
  | 0 => []
  | j + 1 => greedyPrefix K α j ++ [greedyChoice K α (greedyPrefix K α j)]

/-- The greedy sequence: the `j`-th choice (indexed from `0`). It reads only `K` and `α`. -/
noncomputable def greedySeq (K : ι → ι → ℝ) (α : ι → ℝ) (j : ℕ) : ι :=
  greedyChoice K α (greedyPrefix K α j)

theorem greedyPrefix_eq (K : ι → ι → ℝ) (α : ι → ℝ) (j : ℕ) :
    greedyPrefix K α j = (List.range j).map (greedySeq K α) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [greedyPrefix, List.range_succ, List.map_append, ← ih]
    rfl

theorem list_sum_map_range (f : ℕ → ℝ) (j : ℕ) :
    ((List.range j).map f).sum = ∑ i ∈ range j, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

omit [Nonempty ι] in
theorem listPhi_map_range (K : ι → ι → ℝ) (α : ι → ℝ) (c : ℕ → ι) (j : ℕ) (x : ι) :
    listPhi K α ((List.range j).map c) x = approxPhi K α c j x := by
  simp only [listPhi, approxPhi, List.length_map, List.length_range, List.map_map]
  rw [list_sum_map_range]
  rfl

/-- The constructed sequence follows the greedy rule. -/
theorem greedySeq_isGreedy (K : ι → ι → ℝ) (α : ι → ℝ) : IsGreedy K α (greedySeq K α) := by
  intro j x
  show approxPhi K α (greedySeq K α) j (greedyChoice K α (greedyPrefix K α j)) ≤ _
  rw [← listPhi_map_range, ← listPhi_map_range, ← greedyPrefix_eq]
  exact greedyChoice_le K α _ x

/-- **(Tape 1)** for the constructed greedy sequence `greedySeq K α`. -/
theorem greedySeq_norm_mean_sub_le {α : ι → ℝ} {g : ι → H} {K : ι → ι → ℝ} {C ζ : ℝ}
    (hα0 : ∀ c, 0 ≤ α c) (hα1 : ∑ c, α c = 1) (hg : ∀ c, ‖g c‖ ≤ C)
    (hK : ∀ a b, |K a b - ⟪g a, g b⟫_ℝ| ≤ ζ) {M : ℕ} (hM : 1 ≤ M) :
    ‖(M : ℝ)⁻¹ • ∑ i ∈ range M, g (greedySeq K α i) - wmean α g‖ ≤
      C / √(M : ℝ) + √(6 * ζ) :=
  (greedySeq_isGreedy K α).norm_mean_sub_le hα0 hα1 hg hK hM

end Construction

/-! ### The Section 2 variant: minimizing only the linear form -/

/-- Section 2: "the squared length of a centered summand is at most `4D` … even allowing
additive one in each inner-product comparison … the squared norm of the sum increases by at
most `4D + 2` per step". If `‖u_j‖² ≤ B` and `⟪∑_{i<j} u_i, u_j⟫ ≤ ε` for all `j`, then
`‖∑_{i<M} u_i‖² ≤ M (B + 2ε)`. (The paper's case is `B = 4D`, `ε = 1`.) -/
theorem norm_sq_sum_le_of_inner_le (u : ℕ → H) {B ε : ℝ} (hu : ∀ j, ‖u j‖ ^ 2 ≤ B)
    (hin : ∀ j, ⟪∑ i ∈ range j, u i, u j⟫_ℝ ≤ ε) (M : ℕ) :
    ‖∑ i ∈ range M, u i‖ ^ 2 ≤ M * (B + 2 * ε) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, norm_add_sq_real]
    push_cast
    linarith [hu M, hin M]

/-- The same bound for the mean: `‖M⁻¹ ∑_{i<M} u_i‖ ≤ √((B + 2ε) / M)`, i.e.
`O(√(D/M))` in the paper's notation. -/
theorem norm_mean_le_of_inner_le (u : ℕ → H) {B ε : ℝ} (hu : ∀ j, ‖u j‖ ^ 2 ≤ B)
    (hin : ∀ j, ⟪∑ i ∈ range j, u i, u j⟫_ℝ ≤ ε) {M : ℕ} (hM : 1 ≤ M) :
    ‖(M : ℝ)⁻¹ • ∑ i ∈ range M, u i‖ ≤ √((B + 2 * ε) / M) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h := norm_sq_sum_le_of_inner_le u hu hin M
  rw [norm_smul, norm_inv, Real.norm_natCast]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, inv_pow, div_eq_mul_inv]
  calc ((M : ℝ) ^ 2)⁻¹ * ‖∑ i ∈ range M, u i‖ ^ 2 ≤ ((M : ℝ) ^ 2)⁻¹ * (M * (B + 2 * ε)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (B + 2 * ε) * (M : ℝ)⁻¹ := by
        field_simp

end CriticalCounting.Integration

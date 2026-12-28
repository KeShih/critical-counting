import CritFPTAS.klakitDefsLA

/-!
# klakit node `sqrtHiRel_bracket` (relative upper brackets; statement review P6)

Node file of the klakit v1 parallel plan (`reports/KLA-design.md` §12.5–§12.6; node-file
convention §12.5): namespace `CritFPTAS.KLA.N`, main theorem `sqrtHiRel_bracket` with the binders
and conclusion of the frozen statement `CritFPTAS.KLA.sqrtHiRel_bracket` (`KLANodes.lean:171`)
copied verbatim; no `may_assume` entries, hence no `H_` hypotheses.  `sqrtHiRel_bracket_proof` is
the same statement under the name requested by the prover task.

Source: learner.md Lemma 13 "`Δ_k ≤ s_k² ≤ Δ_k/(1−τ)` (upper brackets)"; T4 "rational brackets
`s_-² ≤ q ≤ s_+²` within relative `τ`".

## Proof

Copy of `CritFPTAS.KLA.sqrtLoRel_bracket` (`klakitDefsLA.lean`).  Put `tol := (τ/2)·x/(x+1) > 0`
and `s := lowerSqrt x tol`, so `sqrtHiRel x τ = s + tol` by `rfl` (through `sqrtHi`).  With
`y := √x`:
* lower bound: `y − s ≤ tol` (`sqrt_sub_lowerSqrt_le`), so `0 ≤ y ≤ s + tol`, hence
  `x = y² ≤ (s + tol)²`;
* upper bound: `s ≤ y` (`lowerSqrt_le_sqrt`) and `tol ≤ (τ/2)·y` (from `x/(x+1) ≤ √x`), so
  `s + tol ≤ y(1 + τ/2)`, and `(1 − τ)(1 + τ/2)² = 1 − 3τ²/4 − τ³/4 ≤ 1` gives
  `(1 − τ)(s + tol)² ≤ (1 − τ)(1 + τ/2)² y² ≤ y² = x` (using `0 ≤ 1 − τ`).

Reuse: `CriticalCounting.Walks.HardCore.Arith.{lowerSqrt, lowerSqrt_nonneg, lowerSqrt_le_sqrt,
sqrt_sub_lowerSqrt_le}` (as in `klakitDefsLA.lean` §6), the computation of `hfrac` and `htl` of
`CritFPTAS.KLA.sqrtLoRel_bracket`; Mathlib `Real.sqrt_nonneg`, `Real.sq_sqrt`, `div_le_iff₀`,
`mul_le_mul_of_nonneg_left`, `mul_self_le_mul_self`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.HardCore.Arith (lowerSqrt lowerSqrt_nonneg lowerSqrt_le_sqrt
  sqrt_sub_lowerSqrt_le)

/-- **[PROVED] (v1, statement review P6) Relative upper brackets** (source: learner.md Lemma 13
"`Δ_k ≤ s_k² ≤ Δ_k/(1−τ)` (upper brackets)"; T4 "rational brackets `s_-² ≤ q ≤ s_+²` within
relative `τ`"). -/
theorem sqrtHiRel_bracket {x τ : ℚ} (hx : 0 < x) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    x ≤ sqrtHiRel x τ ^ 2 ∧ (1 - τ) * sqrtHiRel x τ ^ 2 ≤ x := by
  set tol := τ / 2 * x / (x + 1) with htol
  have htol0 : 0 < tol := by positivity
  have h0 := lowerSqrt_nonneg x tol
  have h1 := lowerSqrt_le_sqrt hx.le tol
  have h2 := sqrt_sub_lowerSqrt_le hx.le htol0
  have hsq : sqrtHiRel x τ = lowerSqrt x tol + tol := rfl
  rw [hsq]
  set s := lowerSqrt x tol
  set y := √(x : ℝ) with hydef
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hyy : y ^ 2 = (x : ℝ) := Real.sq_sqrt (by exact_mod_cast hx.le)
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have htolr : ((tol : ℚ) : ℝ) = (τ : ℝ) / 2 * ((x : ℝ) / (x + 1)) := by
    rw [htol]; push_cast; ring
  have hfrac : (x : ℝ) / (x + 1) ≤ y := by
    rw [div_le_iff₀ (by linarith)]
    rw [← hyy]
    nlinarith [mul_nonneg hy0 (sq_nonneg (y - 1 / 2))]
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hτ1r : (τ : ℝ) ≤ 1 := by exact_mod_cast hτ1
  have htl : ((tol : ℚ) : ℝ) ≤ (τ : ℝ) / 2 * y := by
    rw [htolr]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast h0
  have htol0r : (0 : ℝ) < (tol : ℝ) := by exact_mod_cast htol0
  constructor
  · -- `y ≤ s + tol`, both sides nonnegative
    have hlow : y ≤ (s : ℝ) + tol := by linarith
    have h4 := mul_self_le_mul_self hy0 hlow
    have : (x : ℝ) ≤ ((s : ℝ) + tol) ^ 2 := by nlinarith
    exact_mod_cast this
  · -- `s + tol ≤ y (1 + τ/2)`, and `(1 − τ)(1 + τ/2)² ≤ 1`
    have hup : (s : ℝ) + tol ≤ y * (1 + τ / 2) := by linarith
    have h3 : (0 : ℝ) ≤ (s : ℝ) + tol := by linarith
    have h4 := mul_self_le_mul_self h3 hup
    have h5 : (0 : ℝ) ≤ 1 - τ := by linarith
    have h6 := mul_le_mul_of_nonneg_left h4 h5
    have hpoly : (1 - (τ : ℝ)) * (1 + τ / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (τ : ℝ)]
    have h7 : (1 - (τ : ℝ)) * (y * (1 + τ / 2) * (y * (1 + τ / 2))) ≤ y ^ 2 := by
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      nlinarith [mul_le_mul_of_nonneg_left hpoly hy2]
    have : (1 - (τ : ℝ)) * ((s : ℝ) + tol) ^ 2 ≤ x := by nlinarith
    exact_mod_cast this

/-- The same theorem under the name requested by the prover task (`sqrtHiRel_bracket_proof`). -/
theorem sqrtHiRel_bracket_proof {x τ : ℚ} (hx : 0 < x) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    x ≤ sqrtHiRel x τ ^ 2 ∧ (1 - τ) * sqrtHiRel x τ ^ 2 ≤ x :=
  sqrtHiRel_bracket hx hτ hτ1

end CritFPTAS.KLA.N

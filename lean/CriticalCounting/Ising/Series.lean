import CriticalCounting.Ising.CycleRecursion
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# The ratio series `B_H(x)` and its truncation

Section 1.2 of *Critical Ising and Hard-Core Counting: compact self-contained proof* states:

> For residual `H` of the expanded graph, place a fugacity `z` on each nonempty connected even
> subgraph. These are simple cycles, since the residual is subcubic. Set
> `B_H(x) = Z_H(z)/Z_{H−x}(z) − 1`. ...
> `|[z^k] B_H(x)| ≤ 3d(1 − 1/d)^{k−1}`. (2)
> ... It justifies truncating at `K = O_Δ(log((n+2)/ε))` at `z = 1`.

This file makes the formal power series `B_H(x)` precise and proves, with no complex analysis,
that a coefficient bound of the shape (2) lets one evaluate it at `z = 1` and truncate it.

## Definitions

* `ZPolyP U : Polynomial ℝ`: the polymer partition function of the residual `H[U]` as a polynomial
  in the fugacity, `∑_{F ⊆ E(H[U]) even} (∏_{e ∈ F} t_e) X ^ (number of components of F)`; this is
  the existing real-valued `ZPoly` with `z` replaced by the variable `X`
  (`eval_ZPolyP : (ZPolyP U).eval z = ZPoly z U`).  Its constant coefficient is `1`
  (`coeff_ZPolyP_zero`), since only `F = ∅` has no component.
* `Bser U x : PowerSeries ℝ`: the formal power series
  `B_{H[U]}(x) = Z_{H[U]}(z) / Z_{H[U] − x}(z) − 1`, the quotient taken in `ℝ⟦z⟧` (the denominator
  has constant coefficient `1`, so it is invertible).
* `CoeffTail H A r`: the coefficient bound `|[z^k] B_{H[U]}(x)| ≤ A r^{k−1}` for every residual
  `U`, every `x ∈ U` and every `k ≥ 1`.  The paper's (2) is `CoeffTail H (3d) (1 − 1/d)`; it is
  used as a hypothesis in this file and proved for the equality-port expansion in
  `Ising/Tail/Main.lean` (`Ising.portExpansion_coeffTail`).

## Main results

* `eval_one_eq_mul_tsum`: if `P * Q = R` in `ℝ⟦z⟧` with `P`, `R` polynomials and the coefficients
  of `Q` summable, then `R(1) = P(1) · ∑' k, [z^k] Q` (Cauchy product of a finite sum with a
  convergent series; absolute convergence is not needed).
* `ZPoly_one_eq_mul_tsum`: under `CoeffTail H A r` with `0 ≤ r < 1` and `x ∈ U`,
  `Z_{H[U]}(1) = Z_{H[U] − x}(1) · (1 + ∑' k, [z^{k+1}] B_{H[U]}(x))`.
* `abs_tsum_sub_sum_le`: the truncation bound
  `|∑' k, [z^{k+1}] B − ∑_{k < K} [z^{k+1}] B| ≤ A r^K / (1 − r)`.

Deviations from the paper's wording: the paper's `Z_H(z)` is the polynomial `ZPolyP` (the sum over
even edge sets weighted by `z ^ (number of components)`, as in `CriticalCounting.Ising.ZPoly`); the
quotient defining `B_H(x)` is taken in the ring of formal power series, so the coefficients
`[z^k] B_H(x)` are formal.  The paper's bound (2) is a hypothesis here (`CoeffTail`), stated for
all induced residuals `H[U]` and with general constants `A`, `r`; it is discharged for the port
expansion by `Ising.portExpansion_coeffTail` (`Ising/Tail/Main.lean`).
-/

noncomputable section

open Finset

namespace CriticalCounting.Ising

/-! ### Cauchy product of a polynomial and a convergent power series at `z = 1` -/

/-- The coefficients of a polynomial sum to its value at `1`. -/
lemma hasSum_coeff_polynomial (R : Polynomial ℝ) :
    HasSum (fun n => R.coeff n) (R.eval 1) := by
  rw [Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  exact hasSum_sum_of_ne_finset_zero fun n hn =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp only [mem_range, not_lt] at hn; omega)

/-- Shifting a convergent coefficient sequence by `X ^ i` does not change its sum. -/
lemma hasSum_coeff_X_pow_mul {Q : PowerSeries ℝ} {s : ℝ}
    (hQ : HasSum (fun k => PowerSeries.coeff k Q) s) (i : ℕ) :
    HasSum (fun n => PowerSeries.coeff n (PowerSeries.X ^ i * Q)) s := by
  rw [← hasSum_nat_add_iff' i]
  have h0 : ∑ j ∈ range i, PowerSeries.coeff j (PowerSeries.X ^ i * Q) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by simp only [mem_range] at hj; omega)]
  rw [h0, sub_zero]
  simpa only [PowerSeries.coeff_X_pow_mul', le_add_iff_nonneg_left, zero_le, if_true,
    Nat.add_sub_cancel] using hQ

/-- **Cauchy product, `HasSum` form.** If the coefficients of `Q` sum to `s`, the coefficients of
`P * Q` sum to `P(1) · s`, for every polynomial `P`. -/
theorem hasSum_coeff_coe_mul (P : Polynomial ℝ) {Q : PowerSeries ℝ} {s : ℝ}
    (hQ : HasSum (fun k => PowerSeries.coeff k Q) s) :
    HasSum (fun n => PowerSeries.coeff n ((P : PowerSeries ℝ) * Q)) (P.eval 1 * s) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.coe_add, add_mul, map_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial i a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, mul_assoc]
    simp only [PowerSeries.coeff_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    exact (hasSum_coeff_X_pow_mul hQ i).mul_left a

/-- **Key evaluation lemma.** If `P * Q = R` as power series, with `P` and `R` polynomials and the
coefficients of `Q` summable, then `R(1) = P(1) · ∑' k, [z^k] Q`. -/
theorem eval_one_eq_mul_tsum {P R : Polynomial ℝ} {Q : PowerSeries ℝ}
    (h : (P : PowerSeries ℝ) * Q = R) (hQ : Summable fun k => PowerSeries.coeff k Q) :
    R.eval 1 = P.eval 1 * ∑' k, PowerSeries.coeff k Q := by
  have h1 := hasSum_coeff_coe_mul P hQ.hasSum
  simp only [h, Polynomial.coeff_coe] at h1
  exact (hasSum_coeff_polynomial R).unique h1

namespace WeightedMultigraph

variable {V E : Type*} (H : WeightedMultigraph V E)

/-! ### The polymer partition function as a polynomial -/

/-- Only the empty edge set has no components. -/
lemma ncomp_eq_zero_iff {F : Finset E} : H.ncomp F = 0 ↔ F = ∅ := by
  constructor
  · intro h
    by_contra hF
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 hF
    have hmem : H.comp F (H.fst e) ∈ H.comps F := mem_comps.2 ⟨e, he, rfl⟩
    rw [ncomp, card_eq_zero] at h
    rw [h] at hmem
    exact absurd hmem (notMem_empty _)
  · rintro rfl
    classical
    simp [ncomp, comps]

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- The polymer partition function of `H[U]` as a polynomial in the fugacity:
`∑_{F ⊆ E(H[U]) even} (∏_{e ∈ F} t_e) X ^ (number of components of F)`. -/
def ZPolyP (U : Finset V) : Polynomial ℝ :=
  ∑ F ∈ (H.inside U).powerset.filter H.IsEven,
    Polynomial.C (∏ e ∈ F, H.t e) * Polynomial.X ^ H.ncomp F

/-- Evaluating the polynomial gives the real-valued `ZPoly`. -/
theorem eval_ZPolyP (z : ℝ) (U : Finset V) : (H.ZPolyP U).eval z = H.ZPoly z U := by
  simp only [ZPolyP, ZPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

/-- The constant coefficient of `ZPolyP U` is `1`: only `F = ∅` has no component. -/
theorem coeff_ZPolyP_zero (U : Finset V) : (H.ZPolyP U).coeff 0 = 1 := by
  rw [ZPolyP, Polynomial.finsetSum_coeff, sum_eq_single (∅ : Finset E)]
  · simp [(H.ncomp_eq_zero_iff).2 rfl]
  · intro F _ hne
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro h
    exact hne ((H.ncomp_eq_zero_iff).1 h.symm)
  · intro h
    exact absurd (mem_filter.2 ⟨empty_mem_powerset _, H.isEven_empty⟩) h

lemma constantCoeff_ZPolyP (U : Finset V) :
    PowerSeries.constantCoeff (H.ZPolyP U : PowerSeries ℝ) = 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_ZPolyP_zero]

/-! ### The series `B_H(x)` -/

/-- The formal power series `B_{H[U]}(x) = Z_{H[U]}(z) / Z_{H[U] − x}(z) − 1`. -/
def Bser (U : Finset V) (x : V) : PowerSeries ℝ :=
  (H.ZPolyP U : PowerSeries ℝ) * (H.ZPolyP (U.erase x) : PowerSeries ℝ)⁻¹ - 1

/-- `Z_{H[U] − x}(z) · (1 + B_{H[U]}(x)) = Z_{H[U]}(z)` in `ℝ⟦z⟧`. -/
theorem ZPolyP_mul_one_add_Bser (U : Finset V) (x : V) :
    (H.ZPolyP (U.erase x) : PowerSeries ℝ) * (1 + H.Bser U x) = H.ZPolyP U := by
  rw [Bser, add_sub_cancel, mul_comm (H.ZPolyP U : PowerSeries ℝ), ← mul_assoc,
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_ZPolyP]; exact one_ne_zero), one_mul]

/-- `B_{H[U]}(x)` has no constant term. -/
theorem coeff_Bser_zero (U : Finset V) (x : V) : PowerSeries.coeff 0 (H.Bser U x) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, Bser, map_sub, map_mul,
    PowerSeries.constantCoeff_inv, constantCoeff_ZPolyP, constantCoeff_ZPolyP, map_one]
  norm_num

/-- **The coefficient bound (2), as a predicate.** `|[z^k] B_{H[U]}(x)| ≤ A r^{k − 1}` for every
residual `U`, every `x ∈ U` and every `k ≥ 1`.  The paper's (2) is the case `A = 3d`,
`r = 1 − 1/d`, proved for the port expansion as `Ising.portExpansion_coeffTail`. -/
def CoeffTail (A r : ℝ) : Prop :=
  ∀ U : Finset V, ∀ x ∈ U, ∀ k : ℕ, 1 ≤ k →
    |PowerSeries.coeff k (H.Bser U x)| ≤ A * r ^ (k - 1)

variable {H}

section Tail

variable {A r : ℝ} (hT : H.CoeffTail A r) (hr0 : 0 ≤ r) (hr1 : r < 1) {U : Finset V} {x : V}
  (hx : x ∈ U)

include hT hr0 hr1 hx

/-- Under the coefficient bound the shifted coefficients `[z^{k+1}] B` are summable. -/
theorem summable_coeff_Bser :
    Summable fun k => PowerSeries.coeff (k + 1) (H.Bser U x) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left A) fun k => by
    simpa using hT U x hx (k + 1) (by omega)

/-- **Evaluation at `z = 1`.** Under the coefficient bound,
`Z_{H[U]}(1) = Z_{H[U] − x}(1) · (1 + ∑' k, [z^{k+1}] B_{H[U]}(x))`. -/
theorem ZPoly_one_eq_mul_tsum :
    H.ZPoly 1 U =
      H.ZPoly 1 (U.erase x) * (1 + ∑' k, PowerSeries.coeff (k + 1) (H.Bser U x)) := by
  have hs := (summable_coeff_Bser hT hr0 hr1 hx).hasSum
  have hQ : HasSum (fun k => PowerSeries.coeff k (1 + H.Bser U x))
      (1 + ∑' k, PowerSeries.coeff (k + 1) (H.Bser U x)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [PowerSeries.coeff_one, coeff_Bser_zero] using hs
  have h1 := hasSum_coeff_coe_mul (H.ZPolyP (U.erase x)) hQ
  rw [ZPolyP_mul_one_add_Bser] at h1
  simp only [Polynomial.coeff_coe] at h1
  rw [← eval_ZPolyP, ← eval_ZPolyP]
  exact (hasSum_coeff_polynomial _).unique h1

/-- **Truncation bound.** `|∑' k, [z^{k+1}] B − ∑_{k < K} [z^{k+1}] B| ≤ A r^K / (1 − r)`. -/
theorem abs_tsum_sub_sum_le (K : ℕ) :
    |∑' k, PowerSeries.coeff (k + 1) (H.Bser U x) -
        ∑ k ∈ range K, PowerSeries.coeff (k + 1) (H.Bser U x)| ≤ A * r ^ K / (1 - r) := by
  have hs := summable_coeff_Bser hT hr0 hr1 hx
  rw [← hs.sum_add_tsum_nat_add K, add_sub_cancel_left, div_eq_mul_inv]
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (A * r ^ K)
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hg fun i => ?_
  have := hT U x hx (i + K + 1) (by omega)
  rw [Nat.add_sub_cancel] at this
  rw [Real.norm_eq_abs]
  calc _ ≤ A * r ^ (i + K) := this
    _ = A * r ^ K * r ^ i := by rw [pow_add]; ring

end Tail

end WeightedMultigraph

end CriticalCounting.Ising

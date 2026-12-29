import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `dyadic_cs` ([DYADIC-CS], v1, review P2)

Frozen statement: `SCClkRowsNodes.lean:528` (`CritFPTAS.SCClkRows.N.dyadic_cs`); signature copied
from `frozen/scclkrows/plan/PlanSigs.lean`; design report `formalization/reports/SCCLKROWS-design.md`
§10 (C10), §11. `may_assume`: none. Node-file convention (report §11.2): namespace
`CritFPTAS.SCClkRows.NP`, main theorem `NP.dyadic_cs`; `NP.dyadic_cs_proof` is the same theorem
under the name requested by the prover task; `NP.dyadic_cs_asStmt : DyadicCSStmt` is the
`may_assume` form consumed by `row_disc`; helpers prefixed `dyadic_cs_`.

Source (clocks.md §5): "Choose `J(2−p') > D_0+10`. By Cauchy–Schwarz on the dyadic sum, the total
squared norm of the remaining entries of row `v` … is at most `C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`",
from (C15) `D_r ≤ C_J r^{-J}` and `D_r^{p'} ≤ C_J r^{D_0} G^H_{≤10r}(v,x)`.

## Constant

`C' = 2 · C^{2−p} · C`, depending on `p` and `C` only (chosen before `n, D, g`, P16 rule 1).

## Proof

Write `x_k = 2^k ≥ 1` and `e = D₀ − J(2−p) < −10`.

* Pointwise (`dyadic_cs_point`): `D² = D^{2−p} D^p` (`Real.rpow_add'`, valid also at `D = 0`
  since `(2−p)+p = 2 ≠ 0`), `D^{2−p} ≤ (C x^{−J})^{2−p} = C^{2−p} x^{−J(2−p)}` (`Real.rpow_le_rpow`,
  `Real.mul_rpow`, `Real.rpow_mul`), hence `x·D² ≤ C^{2−p} C · x · x^{e} g ≤ C^{2−p} C · x · x^{−9} g
  = C^{2−p} C · x^{−8} g` (`Real.rpow_add`, `Real.rpow_le_rpow_of_exponent_le` with `x ≥ 1`).
* Cauchy–Schwarz (`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` with `r_k = D_k`, `f_k = 2^{−k}`,
  `g'_k = C^{2−p} C x_k^{−8} g_k`; `D_k² = 2^{−k}·(x_k D_k²) ≤ f_k g'_k`):
  `(Σ D_k)² ≤ (Σ_{k<n} 2^{−k}) · Σ g'_k ≤ 2 · C^{2−p} C · Σ x_k^{−8} g_k` (`sum_geometric_two_le`).

Reuse: Mathlib `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`, `sum_geometric_two_le`,
`Real.rpow_add'`, `Real.rpow_add`, `Real.rpow_two`, `Real.rpow_le_rpow`, `Real.mul_rpow`,
`Real.rpow_mul`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_neg`, `Real.rpow_natCast`,
`one_le_pow₀`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows

open Finset

namespace NP

/-- Pointwise step: with `x = 2^k`, `x · D² ≤ C^{2−p} C · x^{−8} g`. -/
theorem dyadic_cs_point {J D₀ p C : ℝ} (hp2 : p < 2) (hJ : D₀ + 10 < J * (2 - p))
    (hC : 0 ≤ C) (k : ℕ) {D g : ℝ} (hD : 0 ≤ D) (hg : 0 ≤ g)
    (h1 : D ≤ C * ((2 : ℝ) ^ k) ^ (-J)) (h2 : D ^ p ≤ C * ((2 : ℝ) ^ k) ^ D₀ * g) :
    (2 : ℝ) ^ k * D ^ 2 ≤ C ^ (2 - p) * C * ((((2 : ℝ) ^ k)⁻¹) ^ 8 * g) := by
  set x : ℝ := (2 : ℝ) ^ k with hx
  have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hx0 : 0 < x := by positivity
  have hq : 0 ≤ 2 - p := by linarith
  have hsplit : D ^ 2 = D ^ (2 - p) * D ^ p := by
    rw [← Real.rpow_add' hD (by rw [sub_add_cancel]; norm_num), sub_add_cancel, Real.rpow_two]
  have hA : D ^ (2 - p) ≤ C ^ (2 - p) * x ^ (-(J * (2 - p))) := by
    calc D ^ (2 - p) ≤ (C * x ^ (-J)) ^ (2 - p) := Real.rpow_le_rpow hD h1 hq
      _ = C ^ (2 - p) * x ^ (-(J * (2 - p))) := by
        rw [Real.mul_rpow hC (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le, neg_mul]
  have hE : x ^ (-(J * (2 - p))) * x ^ D₀ ≤ x ^ (-9 : ℝ) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h9 : x * x ^ (-9 : ℝ) = (x⁻¹) ^ 8 := by
    rw [Real.rpow_neg hx0.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      inv_pow, show x ^ 9 = x * x ^ 8 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hx0.ne',
      one_mul]
  have hK : 0 ≤ C ^ (2 - p) * C := mul_nonneg (Real.rpow_nonneg hC _) hC
  calc x * D ^ 2 = x * (D ^ (2 - p) * D ^ p) := by rw [hsplit]
    _ ≤ x * ((C ^ (2 - p) * x ^ (-(J * (2 - p)))) * (C * x ^ D₀ * g)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hA h2 (Real.rpow_nonneg hD _)
            (mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hx0.le _))) hx0.le
    _ = C ^ (2 - p) * C * (x * (x ^ (-(J * (2 - p))) * x ^ D₀) * g) := by ring
    _ ≤ C ^ (2 - p) * C * (x * x ^ (-9 : ℝ) * g) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hx0.le) hg) hK
    _ = C ^ (2 - p) * C * ((x⁻¹) ^ 8 * g) := by rw [h9]

/-- The node under the name requested by the prover task; type verbatim the frozen statement
`N.dyadic_cs` (`SCClkRowsNodes.lean:528`). -/
theorem dyadic_cs_proof {J D₀ p C : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hJ : D₀ + 10 < J * (2 - p))
    (hC : 0 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (n : ℕ) (D g : ℕ → ℝ), (∀ k, 0 ≤ D k) → (∀ k, 0 ≤ g k) →
      (∀ k, D k ≤ C * ((2 : ℝ) ^ k) ^ (-J)) → (∀ k, D k ^ p ≤ C * ((2 : ℝ) ^ k) ^ D₀ * g k) →
        (∑ k ∈ range n, D k) ^ 2 ≤ C' * ∑ k ∈ range n, (((2 : ℝ) ^ k)⁻¹) ^ 8 * g k := by
  have hK : 0 ≤ C ^ (2 - p) * C := mul_nonneg (Real.rpow_nonneg hC _) hC
  refine ⟨2 * (C ^ (2 - p) * C), by positivity, ?_⟩
  intro n D g hD hg h1 h2
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (range n) (r := D)
    (f := fun k => (1 / (2 : ℝ)) ^ k)
    (g := fun k => C ^ (2 - p) * C * ((((2 : ℝ) ^ k)⁻¹) ^ 8 * g k))
    (fun k _ => by positivity)
    (fun k _ => mul_nonneg hK (mul_nonneg (by positivity) (hg k)))
    (fun k _ => by
      have hpt := dyadic_cs_point hp2 hJ hC k (hD k) (hg k) (h1 k) (h2 k)
      have hhalf : (1 / (2 : ℝ)) ^ k * (2 : ℝ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      calc D k ^ 2 = (1 / (2 : ℝ)) ^ k * ((2 : ℝ) ^ k * D k ^ 2) := by
            rw [← mul_assoc, hhalf, one_mul]
        _ ≤ (1 / (2 : ℝ)) ^ k * (C ^ (2 - p) * C * ((((2 : ℝ) ^ k)⁻¹) ^ 8 * g k)) :=
            mul_le_mul_of_nonneg_left hpt (by positivity))
  have hgs : 0 ≤ ∑ k ∈ range n, C ^ (2 - p) * C * ((((2 : ℝ) ^ k)⁻¹) ^ 8 * g k) :=
    sum_nonneg fun k _ => mul_nonneg hK (mul_nonneg (by positivity) (hg k))
  calc (∑ k ∈ range n, D k) ^ 2
      ≤ (∑ k ∈ range n, (1 / (2 : ℝ)) ^ k) *
          ∑ k ∈ range n, C ^ (2 - p) * C * ((((2 : ℝ) ^ k)⁻¹) ^ 8 * g k) := hCS
    _ ≤ 2 * ∑ k ∈ range n, C ^ (2 - p) * C * ((((2 : ℝ) ^ k)⁻¹) ^ 8 * g k) :=
        mul_le_mul_of_nonneg_right (sum_geometric_two_le n) hgs
    _ = 2 * (C ^ (2 - p) * C) * ∑ k ∈ range n, (((2 : ℝ) ^ k)⁻¹) ^ 8 * g k := by
        rw [← mul_sum]
        ring

/-- The node under its plan name (convention §11.2). -/
theorem dyadic_cs {J D₀ p C : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hJ : D₀ + 10 < J * (2 - p))
    (hC : 0 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (n : ℕ) (D g : ℕ → ℝ), (∀ k, 0 ≤ D k) → (∀ k, 0 ≤ g k) →
      (∀ k, D k ≤ C * ((2 : ℝ) ^ k) ^ (-J)) → (∀ k, D k ^ p ≤ C * ((2 : ℝ) ^ k) ^ D₀ * g k) →
        (∑ k ∈ range n, D k) ^ 2 ≤ C' * ∑ k ∈ range n, (((2 : ℝ) ^ k)⁻¹) ^ 8 * g k :=
  dyadic_cs_proof hp0 hp2 hJ hC

/-- The `may_assume` form consumed by `row_disc`. -/
theorem dyadic_cs_asStmt : DyadicCSStmt := fun hp0 hp2 hJ hC => dyadic_cs_proof hp0 hp2 hJ hC

end NP

end SCClkRows
end CritFPTAS

import CritFPTAS.SCProbMart

/-!
# SCPROB node `azumaW_ae` (NULL-HISTORIES, AZUMA-W in almost-sure form)

Design: `formalization/reports/SCPROB-design.md` §11.5 (NULL-HISTORIES) and §12 (parallel proving
plan; node-file convention §12.2).

Frozen statement: `CritFPTAS.SCProb.azumaW_ae` (`lean/CritFPTAS/SCProbNodes.lean:246`).
`may_assume`: `ex_le_of_supermart_ae` (`SCProbNodes.lean:227`) and `hoeffding_step_ae`
(`SCProbNodes.lean:237`), taken here as the explicit hypotheses `H_ex_le_of_supermart_ae` and
`H_hoeffding_step_ae`, their frozen types specialised to the node's alphabet `α` (universe-safe).

Source (SPINCORE-SIMPLIFIED §3.3): "a weighted conditional sub-Gaussian bound with **predictable**
parameters: fibrewise Hoeffding on finite spaces".

Proof (pattern of `SCProb.azumaW`, `SCProbMart.lean:184–200`): apply `H_ex_le_of_supermart_ae` with
`hκ.nonneg` to `Z v = exp (Ψ v)`, `Ψ = pathSum (fun v a => l X v a − l² B v² / 2)`.  At a
positive-weight extension `v = w ++ u`, `pathSum_concat`, `Real.exp_add` and `Finset.mul_sum` give
`Σ_a κ v a Z (v ++ [a]) = Z v · e^{−l²B v²/2} · Σ_a κ v a e^{l X v a}`, and
`H_hoeffding_step_ae (κ v) (hκ.nonneg _) (hκ.sum_one _) (X v) (hcent u hu hpos) (hbd u hu hpos) l`
bounds the last sum by `e^{l²B v²/2}`.

Reuse (exact names): `CriticalCounting.HardCore.Walk.Entropy.IsKernel` (`.nonneg`, `.sum_one`),
`CriticalCounting.HardCore.Walk.Entropy.ex` (old project); `CritFPTAS.SCProb.pathSum`,
`CritFPTAS.SCProb.pathSum_concat` (`SCProbKernel`); the proof text of `CritFPTAS.SCProb.azumaW`
(`SCProbMart`); Mathlib `Real.exp_add`, `Real.exp_pos`, `Finset.mul_sum`, `Finset.sum_congr`,
`mul_le_mul_of_nonneg_left`.  No new definitions; no `sorry`.

Exports (namespace `CritFPTAS.SCProb.N`): `azumaW_ae` (convention §12.2) and its alias
`azumaW_ae_proof` (same type; the name requested by the prover task).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

section AzumaWAE

variable {α : Type*} [Fintype α]

/-- node `azumaW_ae` (`may_assume`: `ex_le_of_supermart_ae`, `hoeffding_step_ae`, as the explicit
hypotheses `H_ex_le_of_supermart_ae`, `H_hoeffding_step_ae` specialised to the node's `α`).  The
remaining binders and the conclusion are verbatim the frozen statement
`CritFPTAS.SCProb.azumaW_ae`.
**NULL-HISTORIES, AZUMA-W**: `azumaW` with centering and range conditions required only along
positive-weight histories and on positive-weight letters (the source's almost-sure form).
Source (SPINCORE-SIMPLIFIED §3.3): "a weighted conditional sub-Gaussian bound with **predictable**
parameters: fibrewise Hoeffding on finite spaces". -/
theorem azumaW_ae
    (H_ex_le_of_supermart_ae : ∀ {κ : List α → α → ℝ} (hκ : ∀ v a, 0 ≤ κ v a) (Z : List α → ℝ)
      (n : ℕ) (w : List α)
      (hZ : ∀ u : List α, u.length < n →
        (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) →
        ∑ a, κ (w ++ u) a * Z (w ++ u ++ [a]) ≤ Z (w ++ u)),
      ex κ n w Z ≤ Z w)
    (H_hoeffding_step_ae : ∀ (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (x : α → ℝ)
      (hx0 : ∑ a, q a * x a = 0) {B : ℝ} (hxB : ∀ a, q a ≠ 0 → |x a| ≤ B) (l : ℝ),
      ∑ a, q a * Real.exp (l * x a) ≤ Real.exp (l ^ 2 * B ^ 2 / 2))
    {κ : List α → α → ℝ} (hκ : IsKernel κ) (X : List α → α → ℝ) (B : List α → ℝ)
    (l : ℝ) (n : ℕ) (w : List α)
    (hcent : ∀ u : List α, u.length < n →
      (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) →
      ∑ a, κ (w ++ u) a * X (w ++ u) a = 0)
    (hbd : ∀ u : List α, u.length < n →
      (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) →
      ∀ a, κ (w ++ u) a ≠ 0 → |X (w ++ u) a| ≤ B (w ++ u)) :
    ex κ n w (fun v => Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) v)) ≤
      Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) w) := by
  refine H_ex_le_of_supermart_ae hκ.nonneg _ n w fun u hu hpos => ?_
  have hH := H_hoeffding_step_ae (κ (w ++ u)) (hκ.nonneg _) (hκ.sum_one _) (X (w ++ u))
    (hcent u hu hpos) (hbd u hu hpos) l
  simp only [pathSum_concat]
  calc ∑ a, κ (w ++ u) a * Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) (w ++ u) +
          (l * X (w ++ u) a - l ^ 2 * B (w ++ u) ^ 2 / 2))
      = Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) (w ++ u)) *
          Real.exp (-(l ^ 2 * B (w ++ u) ^ 2 / 2)) *
          ∑ a, κ (w ++ u) a * Real.exp (l * X (w ++ u) a) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
        ring
    _ ≤ Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) (w ++ u)) *
          Real.exp (-(l ^ 2 * B (w ++ u) ^ 2 / 2)) * Real.exp (l ^ 2 * B (w ++ u) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
    _ = Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) (w ++ u)) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- alias of `N.azumaW_ae` under the name requested by the prover task (same type: the two
`may_assume` hypotheses, then the frozen statement `CritFPTAS.SCProb.azumaW_ae` verbatim).
Source (SPINCORE-SIMPLIFIED §3.3): "a weighted conditional sub-Gaussian bound with **predictable**
parameters: fibrewise Hoeffding on finite spaces". -/
theorem azumaW_ae_proof
    (H_ex_le_of_supermart_ae : ∀ {κ : List α → α → ℝ} (hκ : ∀ v a, 0 ≤ κ v a) (Z : List α → ℝ)
      (n : ℕ) (w : List α)
      (hZ : ∀ u : List α, u.length < n →
        (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) →
        ∑ a, κ (w ++ u) a * Z (w ++ u ++ [a]) ≤ Z (w ++ u)),
      ex κ n w Z ≤ Z w)
    (H_hoeffding_step_ae : ∀ (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (x : α → ℝ)
      (hx0 : ∑ a, q a * x a = 0) {B : ℝ} (hxB : ∀ a, q a ≠ 0 → |x a| ≤ B) (l : ℝ),
      ∑ a, q a * Real.exp (l * x a) ≤ Real.exp (l ^ 2 * B ^ 2 / 2))
    {κ : List α → α → ℝ} (hκ : IsKernel κ) (X : List α → α → ℝ) (B : List α → ℝ)
    (l : ℝ) (n : ℕ) (w : List α)
    (hcent : ∀ u : List α, u.length < n →
      (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) →
      ∑ a, κ (w ++ u) a * X (w ++ u) a = 0)
    (hbd : ∀ u : List α, u.length < n →
      (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) →
      ∀ a, κ (w ++ u) a ≠ 0 → |X (w ++ u) a| ≤ B (w ++ u)) :
    ex κ n w (fun v => Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) v)) ≤
      Real.exp (pathSum (fun v a => l * X v a - l ^ 2 * B v ^ 2 / 2) w) :=
  azumaW_ae H_ex_le_of_supermart_ae H_hoeffding_step_ae hκ X B l n w hcent hbd

end AzumaWAE

end CritFPTAS.SCProb.N

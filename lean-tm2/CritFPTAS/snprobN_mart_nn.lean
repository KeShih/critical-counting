import CritFPTAS.SCProbKernel

/-!
# SCPROB node `mart_nn`: the canonical MART for nonnegative kernels

Node file for the frozen statement `CritFPTAS.SCProb.mart_nn` (`SCProbNodes.lean:58`); design
report `formalization/reports/SCPROB-design.md` §11.2 (canonical MART) and §12 (proving plan).
`may_assume`: none.

* `N.mart_nn` — the frozen statement, verbatim (assembly name, §12.2 convention).
* `N.mart_nn_proof` — the same statement under the name requested by the prover task.

Source (`G8-readout-B25-B26-D6.md`, S2): "On a finite filtered probability space (𝔽_j), let
Y_j ≥ 0 be 𝔽_j-measurable and A_j be 𝔽_{j−1}-measurable with E[Y_j|𝔽_{j−1}] ≤ e^{A_j}. Then
E[∏_j Y_j e^{−A_j}] ≤ 1, by backward induction."

Proof: backward induction (`mart_nn_ex_le_of_supermart`, a copy of
`SCProb.ex_le_of_supermart` with `IsKernel κ` weakened to `κ ≥ 0`: only `hκ.nonneg` was used),
then the one-step computation of `SCProb.mart` verbatim.

Reused: `CriticalCounting.HardCore.Walk.Entropy.ex` (old project), `SCProb.ex_succ'`,
`SCProb.pathProd_concat`, `SCProb.pathProd_nonneg` (`SCProbKernel`); the proof text of
`SCProb.ex_le_of_supermart` (`SCProbKernel.lean:173`) and `SCProb.mart` (`SCProbMart.lean:153`).
No hypotheses beyond the frozen statement; no `sorry`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

section MartNN

variable {α : Type*} [Fintype α]

/-- Backward induction for a nonnegative kernel (copy of `SCProb.ex_le_of_supermart`, whose proof
uses `IsKernel κ` only through `hκ.nonneg`): a supermartingale along all extensions of `w` for `n`
steps has `ex κ n w Z ≤ Z w`. -/
private theorem mart_nn_ex_le_of_supermart {κ : List α → α → ℝ} (hκ : ∀ v a, 0 ≤ κ v a)
    (Z : List α → ℝ) (n : ℕ) (w : List α)
    (hZ : ∀ u : List α, u.length < n → ∑ a, κ (w ++ u) a * Z (w ++ u ++ [a]) ≤ Z (w ++ u)) :
    ex κ n w Z ≤ Z w := by
  induction n generalizing w with
  | zero => exact le_rfl
  | succ n ih =>
    rw [ex_succ']
    calc ∑ a, κ w a * ex κ n (w ++ [a]) Z ≤ ∑ a, κ w a * Z (w ++ [a]) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hκ w a)
          refine ih (w ++ [a]) fun u hu => ?_
          have := hZ (a :: u) (by simp; omega)
          simpa [List.append_assoc] using this
      _ ≤ Z w := by simpa using hZ [] (by simp)

/-- **MART, canonical form** (nonnegative kernels — probability, sub-probability or unnormalized
transition weights — from any prefix).
Source (`G8-readout-B25-B26-D6.md`, S2): "On a finite filtered probability space (𝔽_j), let
Y_j ≥ 0 be 𝔽_j-measurable and A_j be 𝔽_{j−1}-measurable with E[Y_j|𝔽_{j−1}] ≤ e^{A_j}. Then
E[∏_j Y_j e^{−A_j}] ≤ 1, by backward induction."  Generalizes `mart` (`IsKernel κ` replaced by
`κ ≥ 0`), so that M2's sub-probability kernels ("Sub-probability kernels encode stopping 'after a
bare failure'", `AHRDMart.lean`) are covered. -/
theorem mart_nn (κ : List α → α → ℝ) (hκ : ∀ v a, 0 ≤ κ v a) (Y : List α → α → ℝ)
    (A : List α → ℝ) (hY : ∀ v a, 0 ≤ Y v a) (n : ℕ) (w : List α)
    (hmean : ∀ u : List α, u.length < n →
      ∑ a, κ (w ++ u) a * Y (w ++ u) a ≤ Real.exp (A (w ++ u))) :
    ex κ n w (pathProd fun v a => Y v a * Real.exp (-A v)) ≤
      pathProd (fun v a => Y v a * Real.exp (-A v)) w := by
  refine mart_nn_ex_le_of_supermart hκ _ n w fun u hu => ?_
  set v := w ++ u
  have hZ : 0 ≤ pathProd (fun v a => Y v a * Real.exp (-A v)) v :=
    pathProd_nonneg (fun v a => mul_nonneg (hY v a) (Real.exp_pos _).le) v
  simp only [pathProd_concat]
  calc ∑ a, κ v a * (pathProd (fun v a => Y v a * Real.exp (-A v)) v * (Y v a * Real.exp (-A v)))
      = pathProd (fun v a => Y v a * Real.exp (-A v)) v * Real.exp (-A v) *
          ∑ a, κ v a * Y v a := by
        rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    _ ≤ pathProd (fun v a => Y v a * Real.exp (-A v)) v * Real.exp (-A v) * Real.exp (A v) :=
        mul_le_mul_of_nonneg_left (hmean u hu) (mul_nonneg hZ (Real.exp_pos _).le)
    _ = pathProd (fun v a => Y v a * Real.exp (-A v)) v := by
        rw [mul_assoc, ← Real.exp_add]; simp

/-- `mart_nn` under the name requested by the prover task (statement verbatim). -/
theorem mart_nn_proof (κ : List α → α → ℝ) (hκ : ∀ v a, 0 ≤ κ v a) (Y : List α → α → ℝ)
    (A : List α → ℝ) (hY : ∀ v a, 0 ≤ Y v a) (n : ℕ) (w : List α)
    (hmean : ∀ u : List α, u.length < n →
      ∑ a, κ (w ++ u) a * Y (w ++ u) a ≤ Real.exp (A (w ++ u))) :
    ex κ n w (pathProd fun v a => Y v a * Real.exp (-A v)) ≤
      pathProd (fun v a => Y v a * Real.exp (-A v)) w :=
  mart_nn κ hκ Y A hY n w hmean

end MartNN

end CritFPTAS.SCProb.N

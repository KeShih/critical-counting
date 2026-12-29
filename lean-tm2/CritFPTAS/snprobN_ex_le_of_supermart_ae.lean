import CritFPTAS.SCProbKernel

/-!
# SCPROB node `ex_le_of_supermart_ae`: backward induction along positive-weight histories

Node file for the frozen statement `CritFPTAS.SCProb.ex_le_of_supermart_ae` (`SCProbNodes.lean:227`);
design report `formalization/reports/SCPROB-design.md` §11.5 (NULL-HISTORIES) and §12 (proving plan).
`may_assume`: none.

* `N.ex_le_of_supermart_ae_proof` — the frozen statement, verbatim (name requested by the prover task).
* `N.ex_le_of_supermart_ae` — the same statement under the assembly name (§12.2 convention).

Source (G8 S2): "… E[Y_j|𝔽_{j−1}] ≤ e^{A_j}. Then E[∏_j Y_j e^{−A_j}] ≤ 1, by backward induction"
(conditional expectations are only defined on non-null fibres; statement review 2026-12-23, item 5).

Proof: the backward induction of `SCProb.ex_le_of_supermart` (`SCProbKernel.lean:173`, induction on
`n` generalizing `w`) with `hκ.nonneg w a` replaced by `hκ w a` and, in the step, the zero-weight
split of `Entropy.ex_congr`'s pattern: a letter `a` with `κ w a = 0` contributes `0 ≤ 0`; otherwise
the induction hypothesis at `w ++ [a]` gets its hypotheses from `hZ` at `a :: u` (the positivity
condition along `a :: u` is `κ w a ≠ 0` at index `0` and the one along `u` at indices `i + 1`).
The last step is `hZ []`, whose positivity condition is vacuous.

Reused: `CriticalCounting.HardCore.Walk.Entropy.ex` (old project), `SCProb.ex_succ'`
(`SCProbKernel`); the proof text of `SCProb.ex_le_of_supermart` (`SCProbKernel.lean:173`).
No hypotheses beyond the frozen statement; no `sorry`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

section ExLeOfSupermartAE

variable {α : Type*} [Fintype α]

/-- **NULL-HISTORIES, supermartingale bound** (nonnegative kernels; the supermartingale property is
required only along the positive-weight extensions of `w`).  Source (G8 S2): "… E[Y_j|𝔽_{j−1}] ≤
e^{A_j}. Then E[∏_j Y_j e^{−A_j}] ≤ 1, by backward induction" (conditional expectations are only
defined on non-null fibres; review item 5). -/
theorem ex_le_of_supermart_ae_proof {κ : List α → α → ℝ} (hκ : ∀ v a, 0 ≤ κ v a) (Z : List α → ℝ)
    (n : ℕ) (w : List α)
    (hZ : ∀ u : List α, u.length < n →
      (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) →
      ∑ a, κ (w ++ u) a * Z (w ++ u ++ [a]) ≤ Z (w ++ u)) :
    ex κ n w Z ≤ Z w := by
  induction n generalizing w with
  | zero => exact le_rfl
  | succ n ih =>
    rw [ex_succ']
    calc ∑ a, κ w a * ex κ n (w ++ [a]) Z ≤ ∑ a, κ w a * Z (w ++ [a]) := by
          refine sum_le_sum fun a _ => ?_
          by_cases ha : κ w a = 0
          · simp [ha]
          refine mul_le_mul_of_nonneg_left ?_ (hκ w a)
          refine ih (w ++ [a]) fun u hu hpos => ?_
          have hpos' : ∀ i (hi : i < (a :: u).length),
              κ (w ++ (a :: u).take i) ((a :: u)[i]'hi) ≠ 0 := by
            intro i hi
            cases i with
            | zero => simpa using ha
            | succ i =>
              have := hpos i (by simpa using hi)
              simpa [List.append_assoc] using this
          have := hZ (a :: u) (by simp; omega) hpos'
          simpa [List.append_assoc] using this
      _ ≤ Z w := by simpa using hZ [] (by simp) (fun i hi => by simp at hi)

/-- **NULL-HISTORIES, supermartingale bound** — assembly name (§12.2 convention); the frozen
statement verbatim.  Source (G8 S2): "… E[Y_j|𝔽_{j−1}] ≤ e^{A_j}. Then E[∏_j Y_j e^{−A_j}] ≤ 1,
by backward induction" (conditional expectations are only defined on non-null fibres; review
item 5). -/
theorem ex_le_of_supermart_ae {κ : List α → α → ℝ} (hκ : ∀ v a, 0 ≤ κ v a) (Z : List α → ℝ)
    (n : ℕ) (w : List α)
    (hZ : ∀ u : List α, u.length < n →
      (∀ i (hi : i < u.length), κ (w ++ u.take i) (u[i]'hi) ≠ 0) →
      ∑ a, κ (w ++ u) a * Z (w ++ u ++ [a]) ≤ Z (w ++ u)) :
    ex κ n w Z ≤ Z w :=
  ex_le_of_supermart_ae_proof hκ Z n w hZ

end ExLeOfSupermartAE

end CritFPTAS.SCProb.N

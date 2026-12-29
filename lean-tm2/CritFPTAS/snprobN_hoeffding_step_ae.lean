import CritFPTAS.SCProbMart

/-!
# SCPROB node `hoeffding_step_ae`: fibrewise Hoeffding with the range only on `supp q`

Node file for the frozen statement `CritFPTAS.SCProb.hoeffding_step_ae` (`SCProbNodes.lean:237`);
design report `formalization/reports/SCPROB-design.md` §11.5 (NULL-HISTORIES) and §12 (proving
plan).  `may_assume`: none.

* `N.hoeffding_step_ae` — the frozen statement, verbatim (assembly name, §12.2 convention).
* `N.hoeffding_step_ae_proof` — the same statement under the name requested by the prover task.

Source (SPINCORE-SIMPLIFIED §3.3): "fibrewise Hoeffding on finite spaces".

Proof: apply `SCProb.hoeffding_step` (`SCProbMart.lean:118`, proved) to the truncation
`x' a := if q a = 0 then 0 else x a` with the same `B`.  `0 ≤ B` because some letter has
`q a ≠ 0` (`Finset.exists_ne_zero_of_sum_ne_zero`, since `∑ q = 1`) and `|x a| ≤ B` there; the
centering and the exponential sums agree termwise with those of `x` because `q a = 0` kills the
term.

Reused: `CritFPTAS.SCProb.hoeffding_step` (`SCProbMart`), `Finset.exists_ne_zero_of_sum_ne_zero`
(Mathlib).  No hypotheses beyond the frozen statement; no `sorry`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real

section HoeffdingStepAE

variable {α : Type*} [Fintype α]

/-- **NULL-HISTORIES, fibrewise Hoeffding** with the range condition only on the support of `q`.
Source (SPINCORE-SIMPLIFIED §3.3): "fibrewise Hoeffding on finite spaces". -/
theorem hoeffding_step_ae (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (x : α → ℝ)
    (hx0 : ∑ a, q a * x a = 0) {B : ℝ} (hxB : ∀ a, q a ≠ 0 → |x a| ≤ B) (l : ℝ) :
    ∑ a, q a * Real.exp (l * x a) ≤ Real.exp (l ^ 2 * B ^ 2 / 2) := by
  classical
  -- `0 ≤ B`: the support of `q` is nonempty
  obtain ⟨a0, -, ha0⟩ : ∃ a ∈ (univ : Finset α), q a ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hq1]; exact one_ne_zero)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hxB a0 ha0)
  -- the truncation of `x` to the support of `q`
  let x' : α → ℝ := fun a => if q a = 0 then 0 else x a
  have hqx : ∀ a, q a * x' a = q a * x a := by
    intro a; by_cases h : q a = 0 <;> simp [x', h]
  have hqe : ∀ a, q a * Real.exp (l * x' a) = q a * Real.exp (l * x a) := by
    intro a; by_cases h : q a = 0 <;> simp [x', h]
  have hx'B : ∀ a, |x' a| ≤ B := by
    intro a
    by_cases h : q a = 0
    · simpa [x', h] using hB
    · simpa [x', h] using hxB a h
  have hx'0 : ∑ a, q a * x' a = 0 := by
    rw [← hx0]; exact sum_congr rfl fun a _ => hqx a
  have key := SCProb.hoeffding_step q hq hq1 x' hx'0 hx'B l
  calc ∑ a, q a * Real.exp (l * x a) = ∑ a, q a * Real.exp (l * x' a) :=
        sum_congr rfl fun a _ => (hqe a).symm
    _ ≤ Real.exp (l ^ 2 * B ^ 2 / 2) := key

/-- `hoeffding_step_ae` under the name requested by the prover task (statement verbatim). -/
theorem hoeffding_step_ae_proof (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (x : α → ℝ)
    (hx0 : ∑ a, q a * x a = 0) {B : ℝ} (hxB : ∀ a, q a ≠ 0 → |x a| ≤ B) (l : ℝ) :
    ∑ a, q a * Real.exp (l * x a) ≤ Real.exp (l ^ 2 * B ^ 2 / 2) :=
  hoeffding_step_ae q hq hq1 x hx0 hxB l

end HoeffdingStepAE

end CritFPTAS.SCProb.N

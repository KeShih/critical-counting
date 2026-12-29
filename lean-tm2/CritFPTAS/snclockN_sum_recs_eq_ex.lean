import CritFPTAS.SCClockAPI

/-!
# snclock node `sum_recs_eq_ex` (SCPROB-BRIDGE, review item 6)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`, main theorem `sum_recs_eq_ex` with the binders and
conclusion of the frozen statement `CritFPTAS.SCClock.ClockData.sum_recs_eq_ex`
(`SCClockNodes.lean:324`) copied verbatim, followed by the single `may_assume` hypothesis
`H_recordProb_mul_ex` (the frozen statement `ClockData.recordProb_mul_ex`, `SCClockNodes.lean:315`,
with `V`, `M` fixed and `hM`, `n`, `w`, `F` quantified; signature copied from
`scratch/snclock/PlanSigs.lean` l. 225–230). `sum_recs_eq_ex_proof` is the same theorem under the
name requested by the prover task.

Statement (root form of the record/kernel bridge):
`∑_{r ∈ recs k} P(r) F(r) = ex κ k [] (F ∘ recOf)`.

Source: review item 6, "sum_{r in recs k} recordProb r * F r = ex kappa k [] F-tilde".

Proof. `H_recordProb_mul_ex hM k [] F` at the empty history: `recOf [] = []` (`recOf_nil`),
`r ++ [] = r` (`List.append_nil`), `P([]) = 1` (`recordProb_nil hM`), `1 * x = x` (`one_mul`);
read the resulting identity right to left.

Reuse: `CritFPTAS.SCClock.ClockData.recOf_nil`, `CritFPTAS.SCClock.ClockData.recordProb_nil`
(`SCClockExtDefs.lean`); Mathlib/core `List.append_nil`, `one_mul`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- **The record law is the kernel law** (root form):
`∑_{r ∈ recs k} P(r) F(r) = ex κ k [] (F ∘ recOf)`.

Source: review item 6, "sum_{r in recs k} recordProb r * F r = ex kappa k [] F-tilde". -/
theorem sum_recs_eq_ex (hM : M.Valid) (k : ℕ) (F : List (Finset V) → ℝ)
    (H_recordProb_mul_ex : M.Valid → ∀ (n : ℕ) (w : List M.Alph) (F : List (Finset V) → ℝ),
      M.recordProb (M.recOf w) * ex M.clockKernel n w (fun u => F (M.recOf u)) =
        ∑ r ∈ M.recs n, M.recordProb (r ++ M.recOf w) * F (r ++ M.recOf w)) :
    ∑ r ∈ M.recs k, M.recordProb r * F r = ex M.clockKernel k [] (fun w => F (M.recOf w)) := by
  have h := H_recordProb_mul_ex hM k [] F
  simp only [recOf_nil, List.append_nil, recordProb_nil hM, one_mul] at h
  exact h.symm

/-- The same theorem under the name requested by the node task: the implication from the frozen
statement `ClockData.recordProb_mul_ex` (the `may_assume` entry, hypothesis `H_recordProb_mul_ex`)
to the frozen statement `ClockData.sum_recs_eq_ex` (binders and conclusion verbatim). -/
theorem sum_recs_eq_ex_proof (hM : M.Valid) (k : ℕ) (F : List (Finset V) → ℝ)
    (H_recordProb_mul_ex : M.Valid → ∀ (n : ℕ) (w : List M.Alph) (F : List (Finset V) → ℝ),
      M.recordProb (M.recOf w) * ex M.clockKernel n w (fun u => F (M.recOf u)) =
        ∑ r ∈ M.recs n, M.recordProb (r ++ M.recOf w) * F (r ++ M.recOf w)) :
    ∑ r ∈ M.recs k, M.recordProb r * F r = ex M.clockKernel k [] (fun w => F (M.recOf w)) :=
  sum_recs_eq_ex hM k F H_recordProb_mul_ex

end CD

end CritFPTAS.SCClock.N

import CritFPTAS.SCClockAPI

/-!
# snclock node `sum_recs_succ_append` (SCPROB-BRIDGE, review item 6)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`, main theorem `sum_recs_succ_append` with the binders and
conclusion of the frozen statement `CritFPTAS.SCClock.ClockData.sum_recs_succ_append`
(`SCClockNodes.lean:297`) copied verbatim; no `may_assume` entries, hence no `H_` hypotheses.
`sum_recs_succ_append_proof` is the same theorem under the name requested by the prover task.

Statement (pure combinatorics, no probability): the records of length `k + 1` are `r ++ [N]` with
`r` of length `k` and `N ⊆ B` ("records by their oldest entry"):
`∑_{r ∈ recs (k+1)} F r = ∑_{N ⊆ B} ∑_{r ∈ recs k} F (r ++ [N])`.

Source: review item 6, "a roughly 60-120 line adapter, sum_{r in recs k} recordProb r * F r =
ex kappa k [] F-tilde, with alphabet the subtype of B.powerset, histories reversed".

Proof. Induction on `k`, generalizing `F`. `recs` is built by consing the newest entry, so
`sum_recs_succ_eq` (cons form) gives `∑_{recs (k+1)} F = ∑_{r ∈ recs k} ∑_{N ⊆ B} F (N :: r)`.
* `k = 0`: `recs 0 = {[]}`, and `[] ++ [N] = [N]`.
* `k + 1`: cons form at `k + 1`, then the induction hypothesis at `G r := ∑_{N ⊆ B} F (N :: r)`
  gives `∑_{N' ⊆ B} ∑_{r ∈ recs k} ∑_{N ⊆ B} F (N :: (r ++ [N']))`; on the right, the cons form at
  `k` inside the `N'`-sum gives `∑_{N'} ∑_{r ∈ recs k} ∑_N F ((N :: r) ++ [N'])`, and
  `(N :: r) ++ [N'] = N :: (r ++ [N'])` (`List.cons_append`) closes the step.

Reuse: `CritFPTAS.SCClock.ClockData.sum_recs_succ_eq` (`SCClockExtDefs.lean`, cons form, any
`AddCommMonoid`), the definition `CritFPTAS.SCClock.ClockData.recs` (`SCClock.lean`); Mathlib
`Finset.sum_singleton`, `List.nil_append`, `List.cons_append`, `Finset.sum_congr`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- **Records by their oldest entry** (pure combinatorics): the records of length `k + 1` are
`r ++ [N]` with `r` of length `k` and `N ⊆ B`.

Source: review item 6, "a roughly 60-120 line adapter, sum_{r in recs k} recordProb r * F r =
ex kappa k [] F-tilde, with alphabet the subtype of B.powerset, histories reversed". -/
theorem sum_recs_succ_append (k : ℕ) (F : List (Finset V) → ℝ) :
    ∑ r ∈ M.recs (k + 1), F r = ∑ N ∈ M.B.powerset, ∑ r ∈ M.recs k, F (r ++ [N]) := by
  induction k generalizing F with
  | zero =>
    rw [sum_recs_succ_eq]
    simp only [ClockData.recs, sum_singleton, List.nil_append]
  | succ k ih =>
    rw [sum_recs_succ_eq, ih (fun r => ∑ N ∈ M.B.powerset, F (N :: r))]
    refine sum_congr rfl fun N' _ => ?_
    rw [sum_recs_succ_eq]
    simp only [List.cons_append]

/-- The same theorem under the name requested by the node task (type verbatim the frozen
statement `CritFPTAS.SCClock.ClockData.sum_recs_succ_append`). -/
theorem sum_recs_succ_append_proof (k : ℕ) (F : List (Finset V) → ℝ) :
    ∑ r ∈ M.recs (k + 1), F r = ∑ N ∈ M.B.powerset, ∑ r ∈ M.recs k, F (r ++ [N]) :=
  sum_recs_succ_append k F

end CD

end CritFPTAS.SCClock.N

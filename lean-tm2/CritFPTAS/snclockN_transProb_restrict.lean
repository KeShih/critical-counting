import CritFPTAS.SCClockAPI

/-!
# snclock node `transProb_restrict` (C37-BLOCK, review item 2)

Node file of the CLOCK-DISCRETE v1 parallel plan (`reports/SCCLOCK-design.md` §10). Proves the
frozen statement `CritFPTAS.SCClock.ClockData.transProb_restrict` (`SCClockNodes.lean` l. 227) from
the frozen statement `stepW_restrict` (`may_assume`), passed as the hypothesis `H_stepW_restrict`
appended after the frozen binders (node-file convention §10.2; signature copied from
`scratch/snclock/PlanSigs.lean`).

Frozen statement (one-step block marginal of the joint kernel): for `B' ⊆ B`,
`∑_{N ⊆ B, N ∩ B' = N'} P(N_{k+1} = N | A_k = A) = ∑_I π_{A,k}(I) · P_{B'}(N' | σ = I, A ∩ B')`.

Source: `clocks.md` §10.1, "Under `ν`, the predictable drift of `m` is zero and that of `m̄` equals
`J̄(p − p̄)`, by compensation under its own law".

Proof: `transProb A k N = ∑_I postLaw A k I · stepW I A N`; exchange the two finite sums
(`Finset.sum_comm`), pull `postLaw A k I` out (`Finset.mul_sum`), and apply `H_stepW_restrict` to the
inner `N`-sum. Same pattern as the planner's convention-test proof of `recordProb_restrict`
(`scratch/snclock/PlanSigs.lean`).

Reused: definitions `ClockData.transProb`, `ClockData.postLaw`, `ClockData.stepW` (`SCClock`),
`ClockData.restrictB` (`SCClockExtDefs`); Mathlib `Finset.sum_comm`, `Finset.mul_sum`,
`Finset.sum_congr`.

Hypotheses: only the frozen binders and `H_stepW_restrict` (the frozen statement `stepW_restrict`,
with `V`, `M` fixed and all remaining binders quantified). The file has no unproved steps.

Names: `N.transProb_restrict` follows the plan convention (§10.2, used by the assembly §10.4);
`N.transProb_restrict_proof` is the same theorem under the name requested by the node task.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

variable {V : Type*} [DecidableEq V] {M : ClockData V}

theorem transProb_restrict {B' : Finset V} (hB' : B' ⊆ M.B) (A : Finset V) (k : ℕ)
    (N' : Finset V)
    (H_stepW_restrict : ∀ {B' : Finset V}, B' ⊆ M.B → ∀ (I A N' : Finset V),
      ∑ N ∈ M.B.powerset.filter (fun N => N ∩ B' = N'), M.stepW I A N =
        (M.restrictB B').stepW I (A ∩ B') N') :
    ∑ N ∈ M.B.powerset.filter (fun N => N ∩ B' = N'), M.transProb A k N =
      ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * (M.restrictB B').stepW I (A ∩ B') N' := by
  unfold transProb
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_sum, H_stepW_restrict hB' I A N']

/-- The node theorem under the name requested by the node task (same statement as
`N.transProb_restrict`). -/
theorem transProb_restrict_proof {B' : Finset V} (hB' : B' ⊆ M.B) (A : Finset V) (k : ℕ)
    (N' : Finset V)
    (H_stepW_restrict : ∀ {B' : Finset V}, B' ⊆ M.B → ∀ (I A N' : Finset V),
      ∑ N ∈ M.B.powerset.filter (fun N => N ∩ B' = N'), M.stepW I A N =
        (M.restrictB B').stepW I (A ∩ B') N') :
    ∑ N ∈ M.B.powerset.filter (fun N => N ∩ B' = N'), M.transProb A k N =
      ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * (M.restrictB B').stepW I (A ∩ B') N' :=
  transProb_restrict hB' A k N' H_stepW_restrict

end CritFPTAS.SCClock.N

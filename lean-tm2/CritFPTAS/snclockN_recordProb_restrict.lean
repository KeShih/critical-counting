import CritFPTAS.SCClockAPI

/-!
# snclock node `recordProb_restrict` (C37-BLOCK, review item 2)

Node file of the CLOCK-DISCRETE v1 parallel plan (`reports/SCCLOCK-design.md` §10). Proves the
frozen statement `CritFPTAS.SCClock.ClockData.recordProb_restrict` (`SCClockNodes.lean` l. 203) from
the frozen statement `recW_restrict` (`may_assume`), passed as the hypothesis `H_recW_restrict`
appended after the frozen binders (node-file convention §10.2; signature copied from
`scratch/snclock/PlanSigs.lean`).

Frozen statement (block marginal, projection consistency): for `B' ⊆ B` and a record `r'` of the
experiment observing only `B'`, `∑_{r : r|B' = r'} P(r) = P_{B'}(r')`.

Source: `clocks.md` §10.1, "Denote the joint record law by `ν` and the product of its block
marginals on `B_i` by `π`"; review item 2 (`recordProb_restrict`, checked exactly in rational
arithmetic).

Proof: `P(r) = ∑_I gibbs(I) · recW I r`; exchange the two finite sums (`Finset.sum_comm`), pull
`gibbs(I)` out (`Finset.mul_sum`), apply `H_recW_restrict` to the inner sum; the result is
`(M.restrictB B').recordProb r'` definitionally (`restrictB` changes only `B`, and `gibbs` does not
read `B`). This is the planner's convention-test proof in `scratch/snclock/PlanSigs.lean`, copied.

Reused: definitions `ClockData.recordProb`, `ClockData.recW`, `ClockData.recs`, `ClockData.gibbs`
(`SCClock`), `recRestrict`, `ClockData.restrictB` (`SCClockExtDefs`); Mathlib `Finset.sum_comm`,
`Finset.mul_sum`, `Finset.sum_congr`.

Hypotheses: only the frozen binders and `H_recW_restrict` (the frozen statement `recW_restrict`,
with `V`, `M` fixed and all remaining binders quantified). The file has no unproved steps.

Names: `N.recordProb_restrict` follows the plan convention (§10.2, used by the assembly §10.4);
`N.recordProb_restrict_proof` is the same theorem under the name requested by the node task.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

variable {V : Type*} [DecidableEq V] {M : ClockData V}

theorem recordProb_restrict {B' : Finset V} (hB' : B' ⊆ M.B) (k : ℕ) (r' : List (Finset V))
    (hr' : r' ∈ (M.restrictB B').recs k)
    (H_recW_restrict : ∀ {B' : Finset V}, B' ⊆ M.B → ∀ (I : Finset V) (k : ℕ)
      (r' : List (Finset V)), r' ∈ (M.restrictB B').recs k →
      ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.recW I r =
        (M.restrictB B').recW I r') :
    ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.recordProb r =
      (M.restrictB B').recordProb r' := by
  unfold recordProb
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_sum, H_recW_restrict hB' I k r' hr']
  rfl

/-- The node theorem under the name requested by the node task (same statement as
`N.recordProb_restrict`). -/
theorem recordProb_restrict_proof {B' : Finset V} (hB' : B' ⊆ M.B) (k : ℕ)
    (r' : List (Finset V)) (hr' : r' ∈ (M.restrictB B').recs k)
    (H_recW_restrict : ∀ {B' : Finset V}, B' ⊆ M.B → ∀ (I : Finset V) (k : ℕ)
      (r' : List (Finset V)), r' ∈ (M.restrictB B').recs k →
      ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.recW I r =
        (M.restrictB B').recW I r') :
    ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.recordProb r =
      (M.restrictB B').recordProb r' :=
  recordProb_restrict hB' k r' hr' H_recW_restrict

end CritFPTAS.SCClock.N

import CritFPTAS.SCClockAPI

/-!
# snclock node `posterior_restrict` (C37-BLOCK, review item 2)

Node file of the CLOCK-DISCRETE v1 plan (`reports/SCCLOCK-design.md` §10.2–10.3). The main result
`N.posterior_restrict` carries the frozen binders and conclusion of
`CritFPTAS.SCClock.ClockData.posterior_restrict` (`SCClockNodes.lean` l. 215) verbatim, followed by
the single `may_assume` hypothesis `H_recW_restrict`: the frozen statement of `recW_restrict` with
`V`, `M` fixed and every other binder quantified (signature copied from
`scratch/snclock/PlanSigs.lean`). `N.posterior_restrict_proof` is the same statement under the name
requested by the prover task; the assembly (`snclockFinal.lean`, design log §10.4) uses
`N.posterior_restrict`.

Statement: given only the observations on `B' ⊆ B`, the posterior of `σ` is the posterior of the
experiment observing only `B'`:
`∑_{r : r|B' = r'} P(σ = I, r) = P_{B'}(r') · π^{B'}_{A',k}(I)`, `A' = annSet r'`.

Source: `clocks.md` §10.1, "`m̄_{i,r}` the posterior given just the observations on that block … In
the second law only that one block is observed".

Proof: pull the constant `gibbs I` out of the sum (`Finset.mul_sum`), apply `H_recW_restrict`
(the block marginal of `recW` is the block experiment's `recW`), then T1 (`posterior_eq`) for the
block experiment `M.restrictB B'` (valid by `restrictB_valid`; its configuration law is `M.gibbs`
by `restrictB_gibbs`, `rfl`), with `r'.length = k` from `length_of_mem_recs hr'`. No hypotheses
beyond the frozen ones and `H_recW_restrict`; standard axioms.

Reuse: `CritFPTAS.SCClock.ClockData.posterior_eq`, `length_of_mem_recs` (`SCClock.lean`),
`restrictB_valid`, `restrictB_gibbs` (`SCClockExtDefs.lean`), `Finset.mul_sum` (Mathlib).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- **Block posterior** (node form: frozen statement of
`CritFPTAS.SCClock.ClockData.posterior_restrict` plus the `may_assume` hypothesis
`H_recW_restrict`). Given only the observations on `B' ⊆ B`, the posterior of `σ` is the posterior
of the experiment observing only `B'`:
`∑_{r : r|B' = r'} P(σ = I, r) = P_{B'}(r') · π^{B'}_{A',k}(I)`, `A' = annSet r'`.

Source: `clocks.md` §10.1, "`m̄_{i,r}` the posterior given just the observations on that block … In
the second law only that one block is observed". -/
theorem posterior_restrict (hM : M.Valid) {B' : Finset V} (hB' : B' ⊆ M.B) (k : ℕ)
    (r' : List (Finset V)) (hr' : r' ∈ (M.restrictB B').recs k) (I : Finset V)
    (H_recW_restrict : ∀ {B' : Finset V}, B' ⊆ M.B → ∀ (I : Finset V) (k : ℕ)
      (r' : List (Finset V)), r' ∈ (M.restrictB B').recs k →
      ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.recW I r =
        (M.restrictB B').recW I r') :
    ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.gibbs I * M.recW I r =
      (M.restrictB B').recordProb r' * (M.restrictB B').postLaw (annSet r') k I := by
  rw [← mul_sum, H_recW_restrict hB' I k r' hr']
  have hlen : r'.length = k := length_of_mem_recs hr'
  have h := posterior_eq (restrictB_valid hM B') r' I
  rw [restrictB_gibbs, hlen] at h
  exact h

/-- The same statement under the name requested by the prover task (alias of
`N.posterior_restrict`). -/
theorem posterior_restrict_proof (hM : M.Valid) {B' : Finset V} (hB' : B' ⊆ M.B) (k : ℕ)
    (r' : List (Finset V)) (hr' : r' ∈ (M.restrictB B').recs k) (I : Finset V)
    (H_recW_restrict : ∀ {B' : Finset V}, B' ⊆ M.B → ∀ (I : Finset V) (k : ℕ)
      (r' : List (Finset V)), r' ∈ (M.restrictB B').recs k →
      ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.recW I r =
        (M.restrictB B').recW I r') :
    ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.gibbs I * M.recW I r =
      (M.restrictB B').recordProb r' * (M.restrictB B').postLaw (annSet r') k I :=
  posterior_restrict hM hB' k r' hr' I H_recW_restrict

end CD

end CritFPTAS.SCClock.N

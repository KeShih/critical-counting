import CritFPTAS.SCClockAPI

/-!
# snclock node `recW_restrict` (C37-BLOCK, review item 2)

Node file of the CLOCK-DISCRETE v1 plan (`reports/SCCLOCK-design.md` §10.2–10.3). The main result
`N.recW_restrict` carries the frozen binders and conclusion of
`CritFPTAS.SCClock.ClockData.recW_restrict` (`SCClockNodes.lean` l. 192) verbatim, followed by the
single `may_assume` hypothesis `H_stepW_restrict`: the frozen statement of `stepW_restrict` with
`V`, `M` fixed to the node's own and every other binder quantified (signature copied from
`scratch/snclock/PlanSigs.lean`). `N.recW_restrict_proof` is the same statement under the name
requested by the prover task; the assembly (`snclockFinal.lean`, design log §10.4) uses
`N.recW_restrict`.

Statement (block marginal, per configuration): for `B' ⊆ B` and a record `r'` of the block
experiment, `∑_{r : r|B' = r'} P(r | σ = I) = P_{B'}(r' | σ = I)`.

Source: `clocks.md` §10.1, "Denote the joint record law by `ν` and the product of its block
marginals on `B_i` by `π`"; review item 2, "add `recordProb_restrict` … together with its
per-configuration `recW` form".

Proof: induction on `k`, generalizing `r'`. For `k = 0` both records are `[]` and both weights are
`1`. For `k + 1`, `r' = N' :: r₀'` with `r₀'` a block record of length `k` (`recs`, `mem_image`).
Write the filtered sum as an `if`-sum (`sum_filter`), split the records of length `k + 1` as
`N :: r` (`sum_recs_succ_eq`), and use `recRestrict B' (N :: r) = (N ∩ B') :: recRestrict B' r`
(`rfl`) with `List.cons.injEq`: the condition factors as `recRestrict B' r = r₀'` and `N ∩ B' = N'`.
On `recRestrict B' r = r₀'` the inner `N`-sum is `H_stepW_restrict hB' I (annSet r) N'`, and
`annSet r ∩ B' = annSet r₀'` (`annSet_recRestrict`). The remaining sum over `r` is the IH at
`r₀'`, times `P_{B'}(N' | σ = I, annSet r₀')`; this is `P_{B'}(N' :: r₀' | σ = I)` by the
definition of `recW`. No hypothesis beyond the frozen ones and `H_stepW_restrict`; standard axioms.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- Restricting a cons record restricts its newest entry and its tail (definitional). -/
theorem recW_restrict_recRestrict_cons (B' N : Finset V) (r : List (Finset V)) :
    recRestrict B' (N :: r) = (N ∩ B') :: recRestrict B' r := rfl

/-- The restriction of `N :: r` is `N' :: r₀'` iff `N ∩ B' = N'` and `r|B' = r₀'`. -/
theorem recW_restrict_cons_eq_iff (B' N N' : Finset V) (r r₀' : List (Finset V)) :
    recRestrict B' (N :: r) = N' :: r₀' ↔ N ∩ B' = N' ∧ recRestrict B' r = r₀' := by
  rw [recW_restrict_recRestrict_cons, List.cons.injEq]

/-- A block record of length `k + 1` is `N' :: r₀'` with `N' ⊆ B'` and `r₀'` of length `k`. -/
theorem recW_restrict_mem_recs_succ {B' : Finset V} {k : ℕ} {r' : List (Finset V)}
    (hr' : r' ∈ (M.restrictB B').recs (k + 1)) :
    ∃ N' r₀', r' = N' :: r₀' ∧ r₀' ∈ (M.restrictB B').recs k := by
  simp only [recs, mem_image, mem_product] at hr'
  obtain ⟨⟨N', r₀'⟩, ⟨_, hr₀'⟩, rfl⟩ := hr'
  exact ⟨N', r₀', rfl, hr₀'⟩

theorem recW_restrict {B' : Finset V} (hB' : B' ⊆ M.B) (I : Finset V) (k : ℕ)
    (r' : List (Finset V)) (hr' : r' ∈ (M.restrictB B').recs k)
    (H_stepW_restrict : ∀ {B' : Finset V}, B' ⊆ M.B → ∀ (I A N' : Finset V),
      ∑ N ∈ M.B.powerset.filter (fun N => N ∩ B' = N'), M.stepW I A N =
        (M.restrictB B').stepW I (A ∩ B') N') :
    ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.recW I r =
      (M.restrictB B').recW I r' := by
  induction k generalizing r' with
  | zero =>
    simp only [recs, mem_singleton] at hr'
    subst hr'
    have h0 : (M.recs 0).filter (fun r => recRestrict B' r = []) = {[]} := by
      simp only [recs]
      rfl
    rw [h0, sum_singleton]
    rfl
  | succ k ih =>
    obtain ⟨N', r₀', rfl, hr₀'⟩ := recW_restrict_mem_recs_succ hr'
    rw [sum_filter, sum_recs_succ_eq]
    -- the condition on `N :: r` splits into one on `r` and one on `N`
    have hsplit : ∀ r ∈ M.recs k,
        (∑ N ∈ M.B.powerset,
            if recRestrict B' (N :: r) = N' :: r₀' then M.recW I (N :: r) else 0) =
          if recRestrict B' r = r₀' then
            M.recW I r * (M.restrictB B').stepW I (annSet r₀') N' else 0 := by
      intro r _
      by_cases hr : recRestrict B' r = r₀'
      · rw [if_pos hr, ← hr, annSet_recRestrict, ← H_stepW_restrict hB' I (annSet r) N',
          mul_sum, sum_filter]
        refine sum_congr rfl fun N _ => ?_
        by_cases hN : N ∩ B' = N'
        · rw [if_pos ((recW_restrict_cons_eq_iff B' N N' r _).mpr ⟨hN, rfl⟩), if_pos hN]
          rfl
        · rw [if_neg (fun h => hN ((recW_restrict_cons_eq_iff B' N N' r _).mp h).1), if_neg hN]
      · rw [if_neg hr]
        refine sum_eq_zero fun N _ => ?_
        rw [if_neg (fun h => hr ((recW_restrict_cons_eq_iff B' N N' r r₀').mp h).2)]
    rw [sum_congr rfl hsplit, ← sum_filter, ← sum_mul, ih r₀' hr₀']
    rfl

/-- The same statement under the name requested by the prover task (alias of `N.recW_restrict`). -/
theorem recW_restrict_proof {B' : Finset V} (hB' : B' ⊆ M.B) (I : Finset V) (k : ℕ)
    (r' : List (Finset V)) (hr' : r' ∈ (M.restrictB B').recs k)
    (H_stepW_restrict : ∀ {B' : Finset V}, B' ⊆ M.B → ∀ (I A N' : Finset V),
      ∑ N ∈ M.B.powerset.filter (fun N => N ∩ B' = N'), M.stepW I A N =
        (M.restrictB B').stepW I (A ∩ B') N') :
    ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.recW I r =
      (M.restrictB B').recW I r' :=
  recW_restrict hB' I k r' hr' H_stepW_restrict

end CD

end CritFPTAS.SCClock.N

import CritFPTAS.SCClockAPI

/-!
# snclock node `sum_recs_eq_sum_fin` (SCPROB-BRIDGE, review item 6)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`.

* `sum_recs_eq_sum_fin_proof` (name requested by the node task): the frozen statement
  `CritFPTAS.SCClock.ClockData.sum_recs_eq_sum_fin` (`SCClockNodes.lean:343`), binders and conclusion
  copied verbatim, proved **unconditionally**: the `may_assume` entry `sum_recs_succ_append` is not
  needed.
* `sum_recs_eq_sum_fin`: the plan signature (`scratch/snclock/PlanSigs.lean` l. 236–239, with the
  hypothesis `H_sum_recs_succ_append`, the frozen statement of `sum_recs_succ_append` with `V`, `M`
  fixed), kept only so that the assembly pattern of §10.4 (`N.sum_recs_eq_sum_fin k F
  (H_sum_recs_succ_append := …)`) works unchanged; it is proved from `sum_recs_eq_sum_fin_proof` and
  does not use `H_sum_recs_succ_append`. The assembly may equally use `N.sum_recs_eq_sum_fin_proof k F`.

Statement (pure combinatorics): records as a finite product space,
`∑_{r ∈ recs k} F(r) = ∑_{u : Fin k → Alph} F(recOf (ofFn u))`.

Source: review item 6 (DV and `kl_record` of SCPROB are stated on finite types; `levels.md` §3 (N9),
"For a set selected by a finite random record `R` made from the sample, apply (N9) to each
conditional law and average").

Proof. Induction on `k`, generalizing `F`.
* `k = 0`: `recs 0 = {[]}`; `Fin 0 → Alph` has exactly one element, whose `ofFn` is `[]`, and
  `recOf [] = []`.
* `k + 1`: the cons form `sum_recs_succ_eq` (newest entry first) and the induction hypothesis at
  `G r := ∑_{N ⊆ B} F (N :: r)` give `∑_{u : Fin k → Alph} ∑_{N ⊆ B} F (N :: recOf (ofFn u))`. On the
  right split `Fin (k+1) → Alph` by its **last** letter (`Fin.snocEquiv`, `Fintype.sum_prod_type_right`):
  `ofFn (snoc u a) = ofFn u ++ [a]` (`List.ofFn_succ'`, `Fin.snoc_castSucc`, `Fin.snoc_last`), and
  `recOf (w ++ [a]) = a.1 :: recOf w` (`recOf_append_singleton`); the letter sum is the `B.powerset`
  sum by `sum_alph`. (Splitting by the last letter instead of the first, as in the planner's hint,
  matches the cons form of `recs` directly and makes `sum_recs_succ_append` unnecessary.)

Reuse: `CritFPTAS.SCClock.ClockData.sum_recs_succ_eq`, `recOf_nil`, `recOf_append_singleton`,
`sum_alph` (`SCClockExtDefs`), def `ClockData.recs` (`SCClock`); the equivalence-and-product pattern of
`CritFPTAS.SCProb.ex_eq_sum` (`SCProbKernel.lean`, there with `Fin.consEquiv`); Mathlib
`Fin.snocEquiv`, `Equiv.sum_comp`, `Fintype.sum_prod_type_right`, `List.ofFn_succ'`,
`List.concat_eq_append`, `Fin.snoc_castSucc`, `Fin.snoc_last`, `Finset.univ_unique`,
`Finset.sum_singleton`, `List.ofFn_zero`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- `ofFn` of a snoc-tuple, through the record map: the last letter becomes the newest record entry. -/
theorem sum_recs_eq_sum_fin_recOf_snoc {k : ℕ} (u : Fin k → M.Alph) (a : M.Alph) :
    M.recOf (List.ofFn ((Fin.snocEquiv fun _ : Fin (k + 1) => M.Alph) (a, u))) =
      a.1 :: M.recOf (List.ofFn u) := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, recOf_append_singleton]

/-- **Records as a finite product space** (for DV/`kl_record` on `Ω = Fin k → Alph`):
`∑_{r ∈ recs k} F(r) = ∑_{u : Fin k → Alph} F(recOf (ofFn u))`.

Source: review item 6 (DV and `kl_record` of SCPROB are stated on finite types; `levels.md` §3 (N9),
"For a set selected by a finite random record `R` made from the sample, apply (N9) to each
conditional law and average"). -/
theorem sum_recs_eq_sum_fin_proof (k : ℕ) (F : List (Finset V) → ℝ) :
    ∑ r ∈ M.recs k, F r = ∑ u : Fin k → M.Alph, F (M.recOf (List.ofFn u)) := by
  induction k generalizing F with
  | zero =>
    simp only [ClockData.recs, sum_singleton, univ_unique, List.ofFn_zero, recOf_nil]
  | succ k ih =>
    rw [sum_recs_succ_eq, ih (fun r => ∑ N ∈ M.B.powerset, F (N :: r)),
      ← (Fin.snocEquiv fun _ : Fin (k + 1) => M.Alph).sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_alph (fun N => F (N :: M.recOf (List.ofFn u)))]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_recs_eq_sum_fin_recOf_snoc]

set_option linter.unusedVariables false in
/-- The plan signature (`scratch/snclock/PlanSigs.lean`, §10.2): the frozen statement with the
`may_assume` hypothesis `H_sum_recs_succ_append` appended. The hypothesis is **not used**; the
statement holds unconditionally (`sum_recs_eq_sum_fin_proof`). Kept for the assembly pattern §10.4. -/
theorem sum_recs_eq_sum_fin (k : ℕ) (F : List (Finset V) → ℝ)
    (H_sum_recs_succ_append : ∀ (k : ℕ) (F : List (Finset V) → ℝ),
      ∑ r ∈ M.recs (k + 1), F r = ∑ N ∈ M.B.powerset, ∑ r ∈ M.recs k, F (r ++ [N])) :
    ∑ r ∈ M.recs k, F r = ∑ u : Fin k → M.Alph, F (M.recOf (List.ofFn u)) := by
  exact sum_recs_eq_sum_fin_proof k F

end CD

end CritFPTAS.SCClock.N

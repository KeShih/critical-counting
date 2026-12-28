import CritFPTAS.SCClockAPI

/-!
# snclock node `sum_blockLaw_mul_prod` (C37-BLOCK, review item 2)

Proof of the frozen statement `CritFPTAS.SCClock.ClockData.sum_blockLaw_mul_prod`
(`SCClockNodes.lean` l. 249; design log `reports/SCCLOCK-design.md` §10.3): **`π` is the product
law.** If the blocks `B_i` (`i ∈ J`) are pairwise disjoint with union `B`, then for all test
functions `g_i` of the block records, `E_π[∏_i g_i(r|B_i)] = ∏_i E_{P_{B_i}}[g_i]`.

Source: `clocks.md` §10.2, "Under `π`, the variables `g_i = f̂_i − z_i(u)` are independent, centered
and bounded"; §10.1, "the product of its block marginals on `B_i` by `π`".

Node-file convention (§10.2): namespace `CritFPTAS.SCClock.N`, main theorem
`N.sum_blockLaw_mul_prod` with the frozen binders and conclusion copied verbatim and the two
`may_assume` entries appended as hypotheses (signature copied from `scratch/snclock/PlanSigs.lean`):
* `H_blockLaw_cons` — the frozen statement `ClockData.blockLaw_cons` (`SCClockNodes.lean` l. 237)
  with `V`, `M`, `ι` fixed;
* `H_sum_powerset_biUnion_prod` — the frozen statement `sum_powerset_biUnion_prod`
  (`SCClockNodes.lean` l. 116) with `V`, `ι` fixed.
`N.sum_blockLaw_mul_prod_proof` is the same statement under the name requested by the round-1 task
text. No other hypotheses; standard axioms.

Proof: induction on `k` generalizing `g`. Base: `recs 0 = {[]}` and every block record law gives the
empty record probability one (`recordProb_nil`, `restrictB_valid`). Step: split the records of length
`k + 1` as `N :: r` (`sum_recs_succ_eq`), factor `π(N :: r) = π(r) · ∏_i P_{B_i}(N ∩ B_i | ·)`
(`H_blockLaw_cons`), combine the two products (`prod_mul_distrib`) and sum out `N ⊆ B = ⋃ B_i`
block by block (`H_sum_powerset_biUnion_prod`). The `i`-th factor is then `G_i(r|B_i)` with
`G_i(s) = ∑_{N ⊆ B_i} P_{B_i}(N | A(s), |s|) g_i(N :: s)` (`annSet_recRestrict`,
`length_recRestrict`); the induction hypothesis at `G` and the tower identity of each block experiment
(`sum_recs_succ (restrictB_valid hM (Bs i))`, `length_of_mem_recs`) close the step.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- **`π` is the product law** (node form, `may_assume` as hypotheses). If the blocks `B_i`
(`i ∈ J`) are pairwise disjoint with union `B`, then for all test functions `g_i` of the block
records: `E_π[∏_i g_i(r|B_i)] = ∏_i E_{P_{B_i}}[g_i]`.

Source: `clocks.md` §10.2, "Under `π`, the variables `g_i = f̂_i − z_i(u)` are independent, centered
and bounded"; §10.1, "the product of its block marginals on `B_i` by `π`". -/
theorem sum_blockLaw_mul_prod (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (hdisj : (J : Set ι).PairwiseDisjoint Bs) (hB : M.B = J.biUnion Bs) (k : ℕ)
    (g : ι → List (Finset V) → ℝ)
    (H_blockLaw_cons : M.Valid → ∀ (J : Finset ι) (Bs : ι → Finset V) (N : Finset V)
      (r : List (Finset V)),
      M.blockLaw J Bs (N :: r) = M.blockLaw J Bs r * M.blockKernel J Bs (annSet r) r.length N)
    (H_sum_powerset_biUnion_prod : ∀ (J : Finset ι) (Bs : ι → Finset V),
      (J : Set ι).PairwiseDisjoint Bs → ∀ (h : ι → Finset V → ℝ),
      ∑ N ∈ (J.biUnion Bs).powerset, ∏ i ∈ J, h i (N ∩ Bs i) =
        ∏ i ∈ J, ∑ N ∈ (Bs i).powerset, h i N) :
    ∑ r ∈ M.recs k, M.blockLaw J Bs r * ∏ i ∈ J, g i (recRestrict (Bs i) r) =
      ∏ i ∈ J, ∑ r ∈ (M.restrictB (Bs i)).recs k, (M.restrictB (Bs i)).recordProb r * g i r := by
  induction k generalizing g with
  | zero =>
    simp only [recs, sum_singleton]
    have h0 : M.blockLaw J Bs [] = 1 := by
      unfold blockLaw
      exact prod_eq_one fun i _ => recordProb_nil (restrictB_valid hM (Bs i))
    rw [h0, one_mul]
    refine prod_congr rfl fun i _ => ?_
    rw [recordProb_nil (restrictB_valid hM (Bs i)), one_mul]
    rfl
  | succ k ih =>
    -- the one-step block factor `G_i(s) = ∑_{N ⊆ B_i} P_{B_i}(N | A(s), |s|) g_i(N :: s)`
    let G : ι → List (Finset V) → ℝ := fun i s =>
      ∑ N ∈ (Bs i).powerset, (M.restrictB (Bs i)).transProb (annSet s) s.length N * g i (N :: s)
    have step : ∀ r ∈ M.recs k,
        ∑ N ∈ M.B.powerset, M.blockLaw J Bs (N :: r) * ∏ i ∈ J, g i (recRestrict (Bs i) (N :: r)) =
          M.blockLaw J Bs r * ∏ i ∈ J, G i (recRestrict (Bs i) r) := by
      intro r _
      have hN : ∀ N : Finset V,
          M.blockLaw J Bs (N :: r) * ∏ i ∈ J, g i (recRestrict (Bs i) (N :: r)) =
            M.blockLaw J Bs r * ∏ i ∈ J, ((M.restrictB (Bs i)).transProb (annSet r ∩ Bs i)
              r.length (N ∩ Bs i) * g i ((N ∩ Bs i) :: recRestrict (Bs i) r)) := by
        intro N
        rw [H_blockLaw_cons hM J Bs N r, prod_mul_distrib, mul_assoc]
        rfl
      rw [sum_congr rfl fun N _ => hN N, ← mul_sum]
      congr 1
      have hsum := H_sum_powerset_biUnion_prod J Bs hdisj (fun i N' =>
        (M.restrictB (Bs i)).transProb (annSet r ∩ Bs i) r.length N' *
          g i (N' :: recRestrict (Bs i) r))
      rw [← hB] at hsum
      rw [hsum]
      refine prod_congr rfl fun i _ => ?_
      show _ = ∑ N ∈ (Bs i).powerset, (M.restrictB (Bs i)).transProb
        (annSet (recRestrict (Bs i) r)) (recRestrict (Bs i) r).length N *
          g i (N :: recRestrict (Bs i) r)
      rw [annSet_recRestrict, length_recRestrict]
    rw [sum_recs_succ_eq, sum_congr rfl step, ih G]
    refine prod_congr rfl fun i _ => ?_
    rw [sum_recs_succ (restrictB_valid hM (Bs i)) k]
    refine sum_congr rfl fun s hs => ?_
    show _ * ∑ N ∈ (Bs i).powerset,
      (M.restrictB (Bs i)).transProb (annSet s) s.length N * g i (N :: s) = _
    rw [length_of_mem_recs hs]
    rfl

/-- **`π` is the product law** (the name requested by the round-1 task text; same statement as
`N.sum_blockLaw_mul_prod`, with the `may_assume` entries `blockLaw_cons` and
`sum_powerset_biUnion_prod` as the hypotheses `H_blockLaw_cons`, `H_sum_powerset_biUnion_prod`).

Source: `clocks.md` §10.2, "Under `π`, the variables `g_i = f̂_i − z_i(u)` are independent, centered
and bounded"; §10.1, "the product of its block marginals on `B_i` by `π`". -/
theorem sum_blockLaw_mul_prod_proof (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (hdisj : (J : Set ι).PairwiseDisjoint Bs) (hB : M.B = J.biUnion Bs) (k : ℕ)
    (g : ι → List (Finset V) → ℝ)
    (H_blockLaw_cons : M.Valid → ∀ (J : Finset ι) (Bs : ι → Finset V) (N : Finset V)
      (r : List (Finset V)),
      M.blockLaw J Bs (N :: r) = M.blockLaw J Bs r * M.blockKernel J Bs (annSet r) r.length N)
    (H_sum_powerset_biUnion_prod : ∀ (J : Finset ι) (Bs : ι → Finset V),
      (J : Set ι).PairwiseDisjoint Bs → ∀ (h : ι → Finset V → ℝ),
      ∑ N ∈ (J.biUnion Bs).powerset, ∏ i ∈ J, h i (N ∩ Bs i) =
        ∏ i ∈ J, ∑ N ∈ (Bs i).powerset, h i N) :
    ∑ r ∈ M.recs k, M.blockLaw J Bs r * ∏ i ∈ J, g i (recRestrict (Bs i) r) =
      ∏ i ∈ J, ∑ r ∈ (M.restrictB (Bs i)).recs k, (M.restrictB (Bs i)).recordProb r * g i r :=
  sum_blockLaw_mul_prod hM J Bs hdisj hB k g H_blockLaw_cons H_sum_powerset_biUnion_prod

end CritFPTAS.SCClock.N

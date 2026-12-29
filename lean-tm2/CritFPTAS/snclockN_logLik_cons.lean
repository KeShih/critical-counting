import CritFPTAS.SCClockAPI

/-!
# snclock node `logLik_cons` (C37-BLOCK, review item 2)

Node file of the CLOCK-DISCRETE v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file
convention §10.2). Proves the frozen statement `CritFPTAS.SCClock.ClockData.logLik_cons`
(`SCClockNodes.lean` l. 272).

Statement (**per-step log-likelihood increments**): on records of positive `ν`- and `π`-probability,
`ℓ(N :: r) = ℓ(r) + log P(N | A_k) − ∑_i log P_{B_i}(N ∩ B_i | A_k ∩ B_i)`.

Source: `clocks.md` §10.1, "The log likelihood `ℓ_s` of the record up to `s` has jumps
`log(p_y/p̄_y)` and derivative `−∑_y(p_y − p̄_y)` between jumps"; `G1-clocks.md` §3 §10, "(C37)
becomes a discrete induction: one-step expansions of `exp(γ_kS_k + c₀ℓ_k)`".

Two theorems:
* `N.logLik_cons_proof`: type **verbatim** the frozen statement, proved **unconditionally** (no
  `may_assume` entry is used). The `may_assume` entry `blockLaw_cons` is not needed: `h1` is a
  product of block probabilities, so `Finset.prod_ne_zero_iff` gives the nonvanishing of each block
  factor directly, and the per-block Markov property is applied factor by factor.
* `N.logLik_cons`: the plan signature (`scratch/snclock/PlanSigs.lean`), i.e. the frozen binders plus
  `(H_blockLaw_cons : …)` appended before the colon, so that the assembly pattern of §10.4
  (`N.logLik_cons … (H_blockLaw_cons := …)`) works unchanged; it is `logLik_cons_proof` and does not
  use `H_blockLaw_cons`.

Proof. `ν(N :: r) = ν(r) · P(N | A_k)` (`recordProb_cons hM`), both factors nonzero by `h0` and
`mul_ne_zero_iff`, so `Real.log_mul` splits `log ν(N :: r)`. For each block `i ∈ J`,
`recRestrict (Bs i) (N :: r) = (N ∩ Bs i) :: recRestrict (Bs i) r` is `rfl`, and the Markov property
of the block experiment (`recordProb_cons (restrictB_valid hM (Bs i))`, with
`annSet_recRestrict`, `length_recRestrict`) gives
`P_{B_i}((N :: r)|B_i) = P_{B_i}(r|B_i) · P_{B_i}(N ∩ B_i | annSet r ∩ B_i)`; this product is
nonzero because it is the `i`-th factor of `h1` (`prod_ne_zero_iff`), so `Real.log_mul` splits each
summand; `Finset.sum_add_distrib` and `ring` finish.

Reuse: `CritFPTAS.SCClock.ClockData.recordProb_cons` (`SCClock.lean`),
`CritFPTAS.SCClock.ClockData.restrictB_valid`, `CritFPTAS.SCClock.ClockData.annSet_recRestrict`,
`CritFPTAS.SCClock.ClockData.length_recRestrict` (`SCClockExtDefs.lean`); Mathlib `Real.log_mul`,
`Finset.prod_ne_zero_iff`, `mul_ne_zero_iff`, `Finset.sum_add_distrib`, `Finset.sum_congr`.

Hypotheses: only the frozen binders (`hM : M.Valid`, `h0`, `h1`); for `N.logLik_cons` additionally
the unused plan hypothesis `H_blockLaw_cons` (the frozen statement `blockLaw_cons` with `V`, `M`, `ι`
fixed). The file has no unproved steps.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- Per-block Markov property of the block experiment, in the form used by `logLik_cons`:
`P_{B'}((N :: r)|B') = P_{B'}(r|B') · P_{B'}(N ∩ B' | annSet r ∩ B', |r|)`. -/
private theorem logLik_cons_block (hM : M.Valid) (B' N : Finset V) (r : List (Finset V)) :
    (M.restrictB B').recordProb (recRestrict B' (N :: r)) =
      (M.restrictB B').recordProb (recRestrict B' r) *
        (M.restrictB B').transProb (annSet r ∩ B') r.length (N ∩ B') := by
  have e : recRestrict B' (N :: r) = (N ∩ B') :: recRestrict B' r := rfl
  rw [e, recordProb_cons (restrictB_valid hM B'), annSet_recRestrict, length_recRestrict]

/-- **Per-step log-likelihood increments** (type verbatim the frozen
`CritFPTAS.SCClock.ClockData.logLik_cons`; proved unconditionally). On records of positive `ν`- and
`π`-probability, `ℓ(N :: r) = ℓ(r) + log P(N | A_k) − ∑_i log P_{B_i}(N ∩ B_i | A_k ∩ B_i)`.

Source: `clocks.md` §10.1, "The log likelihood `ℓ_s` of the record up to `s` has jumps
`log(p_y/p̄_y)` and derivative `−∑_y(p_y − p̄_y)` between jumps"; `G1-clocks.md` §3 §10, "(C37)
becomes a discrete induction: one-step expansions of `exp(γ_kS_k + c₀ℓ_k)`". -/
theorem logLik_cons_proof (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (N : Finset V) (r : List (Finset V)) (h0 : M.recordProb (N :: r) ≠ 0)
    (h1 : M.blockLaw J Bs (N :: r) ≠ 0) :
    M.logLik J Bs (N :: r) = M.logLik J Bs r +
      (Real.log (M.transProb (annSet r) r.length N) -
        ∑ i ∈ J, Real.log
          ((M.restrictB (Bs i)).transProb (annSet r ∩ Bs i) r.length (N ∩ Bs i))) := by
  -- the joint law `ν`
  have hν := recordProb_cons hM N r
  rw [hν] at h0
  obtain ⟨h0a, h0b⟩ := mul_ne_zero_iff.mp h0
  -- the blocks
  have h1' : ∀ i ∈ J, (M.restrictB (Bs i)).recordProb (recRestrict (Bs i) (N :: r)) ≠ 0 := by
    unfold blockLaw at h1
    exact prod_ne_zero_iff.mp h1
  have hsum : ∑ i ∈ J, Real.log ((M.restrictB (Bs i)).recordProb (recRestrict (Bs i) (N :: r))) =
      ∑ i ∈ J, (Real.log ((M.restrictB (Bs i)).recordProb (recRestrict (Bs i) r)) +
        Real.log ((M.restrictB (Bs i)).transProb (annSet r ∩ Bs i) r.length (N ∩ Bs i))) := by
    refine sum_congr rfl fun i hi => ?_
    have hne := h1' i hi
    rw [logLik_cons_block hM (Bs i) N r] at hne ⊢
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hne
    exact Real.log_mul ha hb
  unfold logLik
  rw [hν, Real.log_mul h0a h0b, hsum, sum_add_distrib]
  ring

/-- The node theorem in the plan signature (`scratch/snclock/PlanSigs.lean`, convention §10.2): the
frozen binders of `logLik_cons` plus `H_blockLaw_cons` (the frozen statement `blockLaw_cons`, `V`,
`M`, `ι` fixed), for the assembly pattern of §10.4. `H_blockLaw_cons` is **not used**: this is
`logLik_cons_proof`. -/
theorem logLik_cons (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (N : Finset V) (r : List (Finset V)) (h0 : M.recordProb (N :: r) ≠ 0)
    (h1 : M.blockLaw J Bs (N :: r) ≠ 0)
    (H_blockLaw_cons : M.Valid → ∀ (J : Finset ι) (Bs : ι → Finset V) (N : Finset V)
      (r : List (Finset V)),
      M.blockLaw J Bs (N :: r) = M.blockLaw J Bs r * M.blockKernel J Bs (annSet r) r.length N) :
    M.logLik J Bs (N :: r) = M.logLik J Bs r +
      (Real.log (M.transProb (annSet r) r.length N) -
        ∑ i ∈ J, Real.log
          ((M.restrictB (Bs i)).transProb (annSet r ∩ Bs i) r.length (N ∩ Bs i))) := by
  exact logLik_cons_proof hM J Bs N r h0 h1

end CD

end CritFPTAS.SCClock.N

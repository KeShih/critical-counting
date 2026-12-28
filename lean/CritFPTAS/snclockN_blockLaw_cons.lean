import CritFPTAS.SCClockAPI

/-!
# snclock node `blockLaw_cons` (C37-BLOCK, review item 2)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`, main theorem `blockLaw_cons` with the binders and conclusion
of the frozen statement `CritFPTAS.SCClock.ClockData.blockLaw_cons` (`SCClockNodes.lean:237`) copied
verbatim; no `may_assume` entries, hence no `H_` hypotheses. `blockLaw_cons_proof` is the same
statement under the name requested by the prover task.

Statement (**`π` is Markov with the product kernel**):
`π(N :: r) = π(r) · ∏_i P_{B_i}(N ∩ B_i | A_k ∩ B_i)`.

Source: `clocks.md` §10.1, "Denote … the product of its block marginals on `B_i` by `π`"; "The log
likelihood `ℓ_s` of the record up to `s` has jumps `log(p_y/p̄_y)`".

Proof. Unfold `blockLaw`, `blockKernel`; combine the two products (`prod_mul_distrib`); for each
block `i`, `recRestrict (Bs i) (N :: r) = (N ∩ Bs i) :: recRestrict (Bs i) r` is `rfl`, and the
Markov property `recordProb_cons` of the block experiment (valid by `restrictB_valid hM (Bs i)`)
gives `P_{B_i}(r|B_i) · P_{B_i}(N ∩ B_i | annSet (r|B_i), |r|B_i|)`, where
`annSet (r|B_i) = annSet r ∩ B_i` (`annSet_recRestrict`) and `|r|B_i| = |r|`
(`length_recRestrict`). No hypothesis on the blocks (they need not lie in `B` nor be disjoint).

Reuse: `CritFPTAS.SCClock.ClockData.recordProb_cons` (`SCClock.lean`),
`CritFPTAS.SCClock.ClockData.restrictB_valid`, `CritFPTAS.SCClock.ClockData.annSet_recRestrict`,
`CritFPTAS.SCClock.ClockData.length_recRestrict` (`SCClockExtDefs.lean`); Mathlib
`Finset.prod_mul_distrib`, `Finset.prod_congr`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- **`π` is Markov with the product kernel.** `π(N :: r) = π(r) · ∏_i P_{B_i}(N ∩ B_i | A_k ∩ B_i)`.

Source: `clocks.md` §10.1, "Denote … the product of its block marginals on `B_i` by `π`"; "The log
likelihood `ℓ_s` of the record up to `s` has jumps `log(p_y/p̄_y)`". -/
theorem blockLaw_cons (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (N : Finset V) (r : List (Finset V)) :
    M.blockLaw J Bs (N :: r) = M.blockLaw J Bs r * M.blockKernel J Bs (annSet r) r.length N := by
  unfold ClockData.blockLaw ClockData.blockKernel
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have e : recRestrict (Bs i) (N :: r) = (N ∩ Bs i) :: recRestrict (Bs i) r := rfl
  rw [e, recordProb_cons (restrictB_valid hM (Bs i)), annSet_recRestrict, length_recRestrict]

/-- The same theorem under the name requested by the node task (type verbatim the frozen
`ClockData.blockLaw_cons`). -/
theorem blockLaw_cons_proof (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (N : Finset V) (r : List (Finset V)) :
    M.blockLaw J Bs (N :: r) = M.blockLaw J Bs r * M.blockKernel J Bs (annSet r) r.length N :=
  blockLaw_cons hM J Bs N r

end CD

end CritFPTAS.SCClock.N

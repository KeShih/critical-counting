import CritFPTAS.SCClockAPI

/-!
# snclock node `logLik_eq_log_div` (C37-BLOCK, review item 2)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`, main theorem `logLik_eq_log_div` with the binders and
conclusion of the frozen statement `CritFPTAS.SCClock.ClockData.logLik_eq_log_div`
(`SCClockNodes.lean:285`) copied verbatim; no `may_assume` entries, hence no `H_` hypotheses.
`logLik_eq_log_div_proof` is the same theorem under the name requested by the prover task.

Statement (**`ℓ = log(dν/dπ)`**): on records of positive `ν`- and `π`-probability,
`M.logLik J Bs r = log (M.recordProb r / M.blockLaw J Bs r)`.

Source: `clocks.md` §10.1, "`E_ν (dν/dπ)^{c₀} ≤ e^{CαZ}`" (C37) and "The log likelihood `ℓ_s` of
the record".

Proof (copied from the planner's compiled `scratch/snclock/PlanSigs.lean`, l. 201–207). `logLik` is
by definition `log ν(r) − ∑_i log P_{B_i}(r|B_i)` and `blockLaw` is `∏_i P_{B_i}(r|B_i)`. Split the
logarithm of the quotient (`Real.log_div`, using `h0`, `h1`), and the logarithm of the product
(`Real.log_prod`), whose factors are nonzero by `h1` and `Finset.prod_ne_zero_iff`.

Reuse: `CritFPTAS.SCClock.ClockData.logLik`, `CritFPTAS.SCClock.ClockData.blockLaw`
(`SCClockExtDefs.lean`); Mathlib `Real.log_div`, `Real.log_prod`, `Finset.prod_ne_zero_iff`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- **`ℓ = log(dν/dπ)`.** On records of positive `ν`- and `π`-probability.

Source: `clocks.md` §10.1, "`E_ν (dν/dπ)^{c₀} ≤ e^{CαZ}`" (C37) and "The log likelihood `ℓ_s` of
the record". -/
theorem logLik_eq_log_div {ι : Type*} (J : Finset ι) (Bs : ι → Finset V) (r : List (Finset V))
    (h0 : M.recordProb r ≠ 0) (h1 : M.blockLaw J Bs r ≠ 0) :
    M.logLik J Bs r = Real.log (M.recordProb r / M.blockLaw J Bs r) := by
  rw [Real.log_div h0 h1]
  unfold logLik
  unfold blockLaw at h1 ⊢
  rw [Real.log_prod (fun i hi => (prod_ne_zero_iff.mp h1) i hi)]

/-- The same theorem under the name requested by the node task (type verbatim the frozen
`ClockData.logLik_eq_log_div`). -/
theorem logLik_eq_log_div_proof {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (r : List (Finset V)) (h0 : M.recordProb r ≠ 0) (h1 : M.blockLaw J Bs r ≠ 0) :
    M.logLik J Bs r = Real.log (M.recordProb r / M.blockLaw J Bs r) :=
  logLik_eq_log_div J Bs r h0 h1

end CD

end CritFPTAS.SCClock.N

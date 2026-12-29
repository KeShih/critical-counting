import CritFPTAS.SCClockAPI

/-!
# CLOCK-DISCRETE node `clockKernel_isKernel` (SCPROB-BRIDGE, review item 6)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`, main theorem `clockKernel_isKernel` with the binders and
conclusion of the frozen statement `CritFPTAS.SCClock.ClockData.clockKernel_isKernel`
(`SCClockNodes.lean:306`) copied verbatim; no `may_assume` entries, hence no `H_` hypotheses.
`clockKernel_isKernel_proof` is the same theorem under the name requested by the prover task.

Proof: unfold `clockKernel` and split on whether the announced set `annSet (recOf w)` is
independent in `G[S]`. Independent: nonnegativity is `transProb_nonneg`, and the mass is
`∑_{a : Alph} transProb A k a.1 = ∑_{N ⊆ B} transProb A k N = 1` (`sum_alph`, `sum_transProb`).
Not independent: the kernel is the point mass at `∅ ∈ B.powerset`, so nonnegativity is trivial and
the mass is `∑_{N ⊆ B} [N = ∅] = 1` (`sum_alph`, `Finset.sum_ite_eq'`, `Finset.empty_mem_powerset`).

Reuse: `CritFPTAS.SCClock.ClockData.transProb_nonneg` (`SCClockEst.lean`),
`CritFPTAS.SCClock.ClockData.sum_transProb` (`SCClock.lean`),
`CritFPTAS.SCClock.ClockData.sum_alph` (`SCClockExtDefs.lean`);
`CriticalCounting.HardCore.Walk.Entropy.IsKernel` (previous project; the SCPROB kernel model);
Mathlib `Finset.sum_ite_eq'`, `Finset.empty_mem_powerset`.
-/

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- **The clock kernel is a kernel** of the SCPROB kernel model (`IsKernel`).

Source: review item 6, "the parallel SCPROB kernel model (`IsKernel`/`ex`, MART/AZUMA-W/OST/DV,
`kl_record`) has no bridge to the clock record law … FIX: a roughly 60-120 line adapter … kappa
patched on null histories". -/
theorem clockKernel_isKernel (hM : M.Valid) : IsKernel M.clockKernel := by
  refine ⟨fun w N => ?_, fun w => ?_⟩
  · unfold clockKernel
    split_ifs
    · exact transProb_nonneg hM _ _ _
    · exact zero_le_one
    · exact le_refl 0
  · unfold clockKernel
    split_ifs with hA
    · rw [M.sum_alph (fun N => M.transProb (annSet (M.recOf w)) w.length N)]
      exact sum_transProb hM hA w.length
    · rw [M.sum_alph (fun N => if N = ∅ then (1 : ℝ) else 0), sum_ite_eq' M.B.powerset ∅,
        if_pos (empty_mem_powerset M.B)]

/-- **The clock kernel is a kernel** (name requested by the prover task; identical to
`clockKernel_isKernel`).

Source: review item 6, "the parallel SCPROB kernel model (`IsKernel`/`ex`, MART/AZUMA-W/OST/DV,
`kl_record`) has no bridge to the clock record law … FIX: a roughly 60-120 line adapter … kappa
patched on null histories". -/
theorem clockKernel_isKernel_proof (hM : M.Valid) : IsKernel M.clockKernel :=
  clockKernel_isKernel hM

end CD

end CritFPTAS.SCClock.N

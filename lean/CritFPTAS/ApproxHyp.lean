import CritFPTAS.IntegDefs
import CritFPTAS.ScaleMain

/-!
# The approximation hypothesis interface (APPROX-HYP, algorithm.md §2)

Source: `proof/algorithm.md` §2 ("Approximation hypothesis"), `proof/scale.md` §6.

The approximation hypothesis states that the damped local factor `UA` (the product of the
order-independent damping `U` of `scale.md` §6 and the primal weight `A`) has, in every directed
problem and at every level `t`, an approximation on a public table of gauge `exp(O_d(L))` and error
at most `s` in `L²(μ_t)`, with `L = log((2n+2)/s)`.

`UA = Dw(dampStep) · A = (P.toTree hd).exactA (P.dampStep Dp rb bexp)` (the damping `U` is
`dampU = Dw (dampStep)`, Scale`Local`; `exactA b = Dw b · Aw`).  The contact ball and gauge are
`InGauge` / `Reading` (IntegDefs): the faithful interface that the learner consumes.

* `ApproxHyp` : the clean predicate.
* `approx_hyp` : the obligation that it holds.  Its deep inputs — the readout schedule, packets,
  `(B25)`, `(V8)` and the spin core (`READOUT`, `B25`, `V8`, `SPIN-CORE`) — are **not** formalized
  here (the task forbids formalizing the spin core); this single stated-sorry node is their faithful
  interface.
-/

namespace CritFPTAS

open Finset

/-- **APPROX-HYP** (`proof/algorithm.md` §2).  There is a degree constant `C` such that in every
directed problem, for every admissible cutoff/damping `(Dp, rb, bexp)`, every level `t` and every
`s ∈ (0, 1/2)`, the damped primal weight `UA` has a contact product of gauge `e^{C·L}`
(`L = log((2n+2)/s)`) whose `L²(μ_t)` error is at most `s`. -/
def ApproxHyp (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp : ℕ)
      (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
      ∃ fa : Fn d, InGauge P (gaugeExp C n s) fa ∧
        (P.toTree hd).levelNormSq
          (fun tt w => fa tt w - (P.toTree hd).exactA (P.dampStep Dp rb bexp) tt w) t ≤ s ^ 2

-- `approx_hyp` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

end CritFPTAS

import CritFPTAS.PropositionAll
import CritFPTAS.ahm2bFinal

/-!
# Accuracy from (I2), (V9) and (V6) + the readout hypothesis of milestone M2

`AH.approxHypT_of_m2` (ApproxHyp milestone M2, `ahm2bFinal.lean`) derives `ApproxHypT d hd` from
`AH.I2Hyp`, `AH.V9Hyp` and `AH.V6ReadoutHyp`. The last is (V6) of `pivots.md:50–57` paired, at the
same window `R`, with `AH.ReadoutHyp`: the readout inputs on the abstract Φ interface (`RDHyps`:
(R10), (R18) at one loss ε fixed before the block constants, (R19), (B26), LENGTH, the (B25)
identity and bound, RD4, CERT, and the D6/D7 realization fields, including the analytic D7 input
`normQ`). M2 proves the readout itself (RD5, RD8, RD9, RQ, RD11 and the K2 cutoff), so `CoefRead`
is no longer an input.

`proposition_accuracy_of_m2` composes M2 with `proposition_accuracy_of_approxHypT_all`.

## Caveats

These are the same as in `PropositionAll.lean`.

* All four procedure witnesses are noncomputable.
* No running time is claimed.
-/

namespace CritFPTAS

/-- **Accuracy of the estimator from (I2), (V9) and (V6) + ReadoutHyp (milestone M2).** -/
theorem proposition_accuracy_of_m2 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hyp d Qd) (hV9 : AH.V9Hyp d hd) (hV6R : AH.V6ReadoutHyp d hd Qd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_of_approxHypT_all hd (AH.approxHypT_of_m2 d hd Qd hI2 hV9 hV6R)

end CritFPTAS

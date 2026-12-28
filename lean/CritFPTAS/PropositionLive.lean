import CritFPTAS.RQ1Bridgev2q
import CritFPTAS.AHM2v2Final

/-!
# The live accuracy route (2026-12-23): (I2), (V9) and (V6) + the dischargeable readout hypothesis

After the risk-probe round 2 (finding A5 V1/V4) the dischargeable analytic inputs are:

* `AH.I2Hypq`, `AH.V9Hypq`: (I2) and (V9) with the clause `Fintype.card V ≤ n` (line `rq1`);
* `AH.V6ReadoutHyp2Onq … AH.admCard`: (V6) paired with `ReadoutHyp2` — the M2 v2 readout inputs
  (`RDHyps2`: forecast objects depend on the hidden data, (R19)/(B26) in integrated form) with the clause
  `Fintype.card V ≤ n` (line `ahm2v2`).

`proposition_accuracy_live` composes the bridge `proposition_accuracy_of_m2_v2Card` (RQ1Bridgev2q) with the
proved M2 v2 theorem `AH.coefReadCard_of_readout_v2` (AHM2v2Final), so its only hypotheses are these three
inputs. The conclusion is the accuracy statement of `proposition_accuracy_of_approxHypT_all`, verbatim.

Caveats (as in `PropositionAll.lean`): the four procedure witnesses are noncomputable here (the computable
procedures are the SPEC-V3 line), and no running time is claimed.
-/

namespace CritFPTAS

/-- **Accuracy of the estimator from the live (dischargeable) analytic inputs.** -/
theorem proposition_accuracy_live {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hypq d Qd) (hV9 : AH.V9Hypq d hd) (hV6R : AH.V6ReadoutHyp2Onq d hd Qd AH.admCard) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_of_m2_v2Card (@AH.coefReadCard_of_readout_v2) hd Qd hI2 hV9 hV6R

end CritFPTAS

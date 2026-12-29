import CritFPTAS.ShortShared4N_coefReadPos
import CritFPTAS.ShortShared4N_coefReadT0
import CritFPTAS.PropositionLive

/-!
# The repaired live capstone at the AH level (`ShortShared4Live`; sorry-free)

Design log `reports/COMP2-V41-design.md`, Review round 1 (P2).  New file; standard axioms; it imports the two node
proofs (not the skeleton `ShortShared4Nodes.lean`) and only AH-level modules (no READOUT-ASM v4).

`proposition_accuracy_live` (`PropositionLive.lean:25`) takes `AH.V6ReadoutHyp2Onq … admCard`, which contains
`AH.ReadoutHyp2On` and hence the `t = 0` readout model; by the report's §3.3 analysis (believed, **not Lean**) that
hypothesis is unsatisfiable.  The replacement below takes the weaker `V6ReadoutHyp2OnqPos … admCard`
(`v6ReadoutHyp2OnqPos_of`) and has the same conclusion (Expr-identical after the shared binders
`{d} (hd) {m} (Qd)`; scratch `checks/Check.lean`).  It is safe whether §3.3 is true or not.

* `approxHypTq_of_pos` — `ApproxHypTq` from the primed (I2), (V9) and `V6ReadoutHyp2OnqPos … admCard`
  (`RQ1Bridgev2q.approxHypTq_of_m2_v2Card` with the two nodes in place of `coefReadCard_of_readout_v2`; moved
  here from `ShortShared4.lean`, same name);
* **`CritFPTAS.proposition_accuracy_livePos`** — the proposed named live capstone (report §7, V41-5);
* `proposition_accuracy_livePos_of_live` — the old hypothesis set gives the new one (so `livePos` subsumes `live`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ShortShared4

open Finset MeasureTheory CritFPTAS.AH

/-- **M2 v2 composed with the primed M1, nonempty paths**: the primed (I2), (V9) and the primed (V6) paired with
`ReadoutHyp2OnPos … admCard` give `ApproxHypTq`. -/
theorem approxHypTq_of_pos (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (hI2 : I2Hypq d Qd)
    (hV9 : V9Hypq d hd) (hV6R : V6ReadoutHyp2OnqPos d hd Qd admCard) : ApproxHypTq d hd := by
  obtain ⟨cZ, CZ, hcZ, h⟩ := hV6R
  exact m1_approxHypTq_paired d hd Qd hI2 hV9 ⟨cZ, CZ, hcZ, fun δ hδ => (h δ hδ).imp fun R hR =>
    ⟨hR.1, coefReadq_of_coefReadOn_card d hd Qd R
      (N.coefReadT0_proof d hd Qd R admCard (N.coefReadPos_proof d hd Qd R admCard hR.2))⟩⟩

end CritFPTAS.ShortShared4

namespace CritFPTAS

set_option linter.unusedVariables false in
/-- **Accuracy of the estimator from the live analytic inputs, readout on the nonempty paths only.** The
replacement of `proposition_accuracy_live`: hypothesis `V6ReadoutHyp2OnqPos` (weaker) in place of
`V6ReadoutHyp2Onq`; conclusion verbatim. -/
theorem proposition_accuracy_livePos {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hypq d Qd) (hV9 : AH.V9Hypq d hd)
    (hV6R : ShortShared4.V6ReadoutHyp2OnqPos d hd Qd AH.admCard) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_of_approxHypTq_all hd (ShortShared4.approxHypTq_of_pos d hd Qd hI2 hV9 hV6R)

set_option linter.unusedVariables false in
/-- `proposition_accuracy_livePos` subsumes `proposition_accuracy_live`: from the old hypotheses. -/
theorem proposition_accuracy_livePos_of_live {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hypq d Qd) (hV9 : AH.V9Hypq d hd) (hV6R : AH.V6ReadoutHyp2Onq d hd Qd AH.admCard) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_livePos hd Qd hI2 hV9 (ShortShared4.v6ReadoutHyp2OnqPos_of hV6R)

end CritFPTAS

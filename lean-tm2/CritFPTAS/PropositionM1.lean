import CritFPTAS.PropositionAll
import CritFPTAS.AHM1

/-!
# Accuracy from the three named analytic inputs of milestone M1

`AH.m1_approxHypT_paired` (ApproxHyp milestone M1, `AHM1.lean`) derives `ApproxHypT d hd` from three
named source inputs, stated on concrete objects. These inputs refer to any fixed quadrature
`Qd : AH.Quadrature d m`.

* `AH.I2Hyp d Qd` is (I2) of `interpolation.md:24–29`: polynomial bounds on the polynomial `H` on
  a tube, in the live augmented norm.
* `AH.V9Hyp d hd` is (V9) of `pivots.md:113` and `static.md:3`: a polynomial exponential moment of
  the bias charge.
* `AH.V6CoefRead d hd Qd` is (V6) of `pivots.md:50–57` together with `CoefRead`, the readout
  S2–S4 of `combination.md` and `readout.md`. Both are stated at the same window `R`. This is the
  source's order: (V6) chooses `R` after `δ`.

`proposition_accuracy_of_m1` composes M1 with `proposition_accuracy_of_approxHypT_all`. Its
remaining hypotheses are exactly these three inputs. Proving them is the remaining analytic content:
the spin core and the readout.

## Caveats

These are the same as in `PropositionAll.lean`.

* All four procedure witnesses are noncomputable.
* No running time is claimed.
-/

namespace CritFPTAS

/-- **Accuracy of the estimator from the three named analytic inputs (I2), (V9), (V6)+CoefRead.** -/
theorem proposition_accuracy_of_m1 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (hI2 : AH.I2Hyp d Qd) (hV9 : AH.V9Hyp d hd) (hV6R : AH.V6CoefRead d hd Qd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_of_approxHypT_all hd (AH.m1_approxHypT_paired d hd Qd hI2 hV9 hV6R)

end CritFPTAS

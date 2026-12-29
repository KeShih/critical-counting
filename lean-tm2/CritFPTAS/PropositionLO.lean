import CritFPTAS.Proposition
import CritFPTAS.LinOracleT

/-!
# The Proposition with the two specifications already discharged

`proposition_accuracy_of_approxHypT` takes four procedure specifications as hypotheses. Two of them
now have proved witnesses:

* `DampSpecT dampRound`. This is `dampSpecT_dampRound`, the rounding of `cycleSum`, via P14.
* `LinOracleSpecT LOT.linOracleMin`. This is `LOT.linOracleSpecT_linOracleMin` in `LinOracleT.lean`:
  a minimal-size accurate output, which exists by SDP exactness and certified rational rounding.

`proposition_accuracy_of_approxHypT_lo` plugs in these two witnesses. Its remaining hypotheses are
**`ApproxHypT` and the two specifications `CompressSpecT` and `ContactIntSpecT`**.

Caveats. These are the same as for `Proposition.lean`, plus one more.

* Both witnesses are noncomputable. `dampRound` takes the real ceiling of `cycleSum`.
  `linOracleMin` is defined by `Nat.find` and choice.
* So the estimator is a mathematical function, not yet an algorithm, and no running time is
  claimed. The computable procedures are inventory nodes DAMP-COMPUTABLE and
  LINORACLE-COMPUTABLE / SDP-PREC. The cost proof is node MS-A.
-/

namespace CritFPTAS

/-- **algorithm.md §2 Proposition, accuracy part, with the damping and linear-oracle
specifications discharged.** The remaining hypotheses are `ApproxHypT`, `CompressSpecT` and
`ContactIntSpecT`. -/
theorem proposition_accuracy_of_approxHypT_lo {d : ℕ} (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts),
      ∀ (compress : CompressProcT d) (contactInt : ContactIntProcT d),
      CompressSpecT hd compress → ContactIntSpecT hd tab contactInt →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨r, tab, tabsF, c, h⟩ := proposition_accuracy_of_approxHypT hd hAH
  exact ⟨r, tab, tabsF, c, fun compress contactInt hC hCI =>
    h compress LOT.linOracleMin contactInt dampRound hC LOT.linOracleSpecT_linOracleMin hCI
      (dampSpecT_dampRound hd)⟩

end CritFPTAS

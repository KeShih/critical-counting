import CritFPTAS.PropositionLO
import CritFPTAS.IntegT4Nodes

/-!
# The Proposition with three of the four specifications discharged

This file extends `PropositionLO.lean` by one more specification. `ContactIntSpecT` is satisfiable
for every local table, by `I4.exists_contactIntSpecT` (the `IntegT4*` modules, integration.md §4).
`proposition_accuracy_of_approxHypT` returns its table existentially, so the contact procedure is
chosen after the table.

The remaining hypotheses of `proposition_accuracy_of_approxHypT_compress` are **`ApproxHypT` and
`CompressSpecT`**.

Caveats. These are the same as in `PropositionLO.lean`.

* All three witnesses are noncomputable: `dampRound`, `LOT.linOracleMin`, and the minimal-size
  contact procedure `I4.contactIntMin`.
* So the estimator is a mathematical function, not yet an algorithm, and no running time is claimed.
-/

namespace CritFPTAS

/-- **algorithm.md §2 Proposition, accuracy part, with the damping, linear-oracle and
contact-integration specifications discharged.** The remaining hypotheses are `ApproxHypT` and
`CompressSpecT`. -/
theorem proposition_accuracy_of_approxHypT_compress {d : ℕ} (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d),
      ∀ (compress : CompressProcT d), CompressSpecT hd compress →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨r, tab, tabsF, c, h⟩ := proposition_accuracy_of_approxHypT_lo hd hAH
  obtain ⟨ci, hci⟩ := I4.exists_contactIntSpecT hd tab
  exact ⟨r, tab, tabsF, c, ci, fun compress hC => h compress ci hC hci⟩

end CritFPTAS

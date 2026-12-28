import CritFPTAS.PropositionCI
import CritFPTAS.IntegT5Nodes

/-!
# The Proposition with all four procedure specifications discharged

`CompressSpecT` is satisfiable by `I5.exists_compressSpecT`, proved in the `IntegT5*` modules
(integration.md §5, (I18)). This file combines it with `proposition_accuracy_of_approxHypT_compress`.

**The only remaining hypothesis is `ApproxHypT d hd`.**

## What the theorem states

Assume `ApproxHypT` and `2 ≤ d`. Then there are a local table, per-level tables, algorithm constants
and procedures for contact integration and compression such that the following holds. The
estimator `fptasEstT`, run with `dampRound`, `LOT.linOracleMin` and those two procedures, has
relative error at most `ε` on every graph of maximum degree at most `d + 1`.

## Caveats

These are the same as in `PropositionLO.lean` and `PropositionCI.lean`.

* All four witnesses are noncomputable:
  * `dampRound`;
  * `LOT.linOracleMin`;
  * `I4.contactIntMin`;
  * `I5.compressMin`.
* So the estimator is a mathematical function, not yet an algorithm.
* No running time is claimed.
* The computable procedures and the cost bound (Milestone A) are separate inventory obligations.
-/

namespace CritFPTAS

/-- **algorithm.md §2 Proposition, accuracy part, with all four procedure specifications
discharged.** The only remaining hypothesis is `ApproxHypT`. -/
theorem proposition_accuracy_of_approxHypT_all {d : ℕ} (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨r, tab, tabsF, c, ci, h⟩ := proposition_accuracy_of_approxHypT_compress hd hAH
  obtain ⟨cmp, hcmp⟩ := I5.exists_compressSpecT hd
  exact ⟨r, tab, tabsF, c, ci, cmp, h cmp hcmp⟩

end CritFPTAS

import CritFPTAS.SCForestDefs
import CritFPTAS.WalksT2SubDefs

/-!
# SC-FOREST (obligation `scforest`): bridge to WALKS-15 (sorry-free, v2)

Design report: `formalization/reports/SCFOREST-design.md` §10 (statement review item "WALKS-15 now in
the root"). The exterior graph `H = G[S] − V(P_t)` of SC-FOREST (`extG`, `exH`) is definitionally
WALKS-15's exterior graph `Walks.exG` at `G := G[S]`. Provers who use WALKS-15 import this module.

WALKS-15 lemmas the node provers should reuse (all in the root, list model of `Walks`):
* `Walks.chordSum`, `Walks.t2_chord` (`WalksT2Help`): the exponential moment of the spine back-chord
  count `Σ_j |backs(P_j)|/d`, i.e. the spine–spine half of [DEPTH0];
* `Walks.supPref`, `Walks.stopE_supPref_le`, `Walks.t2_sup` (`WalksT2Defs`, `w15bFinal`): the supremum
  over live prefixes costs a factor `n` (the list-model form of [PREF-MAX], report R-4);
* `Walks.dartStopE`, `Walks.dartDisp_eq` (`Walks15Defs`, `Walks15`): starts from an incoming dart, the
  list-model form of the reversed starts;
* `Walks.prefCharge`, `Walks.om_list`, `Walks.om_list_root` (`Walks15`): Khas'minskii (ordered
  moments) on the list model.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest

/-- `extG P vs` (SC-FOREST) is `Walks.exG P.GS vs` (WALKS-15), by definition. -/
theorem extG_eq_exG {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (vs : Finset V) : extG P vs = Walks.exG P.GS vs := rfl

/-- The exterior graph at a prefix path is WALKS-15's exterior graph of its vertex set. -/
theorem exH_eq_exG {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (l : List V) : exH P l = Walks.exG P.GS l.toFinset := rfl

end SCForest
end CritFPTAS

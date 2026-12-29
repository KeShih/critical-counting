import CritFPTAS.SCHrelLib

/-!
# schrel node `g3Un_counted` (the route of (G3) test 1 is a `pairLen` summand)

Frozen statement: `lean/CritFPTAS/SCHrelNodes.lean`, theorem `CritFPTAS.SC.Hrel.g3Un_counted`
(frozen v1, sha256 `00f6ae21…cb8c`).  Proved here as `CritFPTAS.SC.Hrel.N.g3Un_counted` with the
verbatim type; `may_assume`: none.

Source: `geometry.md:42` "Indeed (N1) bounds the first sum after fixing the split locations";
levels.md (N1) "`T_{ij,l}` … length `l` simple paths between their images other than the physical
realization of their natural route".

Proof: the route is `π = splice E μ L p q`; its length is `p + |μ| + q` (`splice_length`), it
starts at `v_e` and ends at `v_l` (`splice_head`, `splice_getLast`), it is simple by the test, and
it differs from the (N1) natural route because that route is the root's `natRoute v e l`
(`natRoute_bb`).  The split data are `splice_take` and `splice_drop_rev`.
-/

namespace CritFPTAS.SC.Hrel.N

open CritFPTAS.SC.Phi.Filter (FGeom IsWalk splice natRun)

variable {V : Type} [DecidableEq V]

/-- **Node `g3Un_counted`** (proof of the frozen statement). -/
theorem g3Un_counted [Fintype V] (X : FGeom V) [DecidableRel X.G.Adj] {D e l : ℕ}
    {E L : List V} (h : G3Un X D e l E L) :
    ∃ (p c q : ℕ) (π : List V), p < E.length ∧ q < L.length ∧ c ≤ D ∧
      CoreCounted X.G (bb X) (p + c + q) e l π ∧ π.take (p + 1) = E.take (p + 1) ∧
      (π.drop (p + c)).reverse = L.take (q + 1) := by
  obtain ⟨hel, hlN, hE0, hL0, -, p, q, μ, hp, hq, hμw, hμ0, hμ1, hμl, ⟨-, hnd, hch⟩, hnat⟩ := h
  have hμne : μ ≠ [] := hμw.1
  have hμpos : 1 ≤ μ.length := List.length_pos_iff.mpr hμne
  refine ⟨p, μ.length - 1, q, splice E μ L p q, hp, hq, by omega, ?_,
    splice_take E μ L p q hp, splice_drop_rev E μ L p q hp hq hμ0 hμ1 hμne⟩
  refine coreCounted_of X (by omega) hlN (by omega) ?_ ?_ hnd hch ?_ ?_
  · rw [splice_head E μ L p q hp, hE0]
  · rw [splice_getLast E μ L p q hp hq hμ0 hμ1 hμne, hL0]
  · rw [splice_length E μ L p q hp hq hμ0]
    omega
  · rw [natRoute_bb X hel.le hlN]
    exact hnat

end CritFPTAS.SC.Hrel.N

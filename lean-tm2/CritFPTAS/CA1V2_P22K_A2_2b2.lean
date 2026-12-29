import CritFPTAS.CA1V2_P22K_A2_2b2_cx

/-!
# CA-1 v2, P22K A2.2b2 under its requested name

Target: `P22.K.A22.A2_2b2` (CA1V2_P22K_A2_2_Split.lean:87; frozen, sha256 `58a0e555…8c3f6`
in `frozen-snapshots/p22k-round2/SHA256SUMS`). For every admissible `T`, the families of at least
two records of `records w` that pass `keep T` within the grade budget inject into the occurrences
of `recorded w` that have at least two components and admit `T`.

The proof is the Codex-track theorem `a2_2b2_proof_cx` (CA1V2_P22K_A2_2b2_cx.lean). Its route:
* `multiBwd`: a family is assembled by binary merges over its mark sets. Distinct identifiers
  make the mark sets pairwise disjoint (`apart_of_keep`), and the merged list is a recorded
  occurrence with `T` affordable and with at least two components (`assembled_data`).
* `binary` (CA1V2_P22K_A2_2b2_cx_Merge.lean) reduces a merge to `Joins`. A free side is handled
  by the P16 equivalence `grouped_split_equiv`. The two-wall case `WallJoin` reduces to
  `WallPath` (Trace, Order), which is proved there as `Back.wallPath_proof` (Base, Start, Focus,
  Move: frontier invariance of the D3 menus and of the joined obstacles).

No hypothesis is needed; in particular `A1_1` is not used. This file adds no mathematics.
-/

namespace CritFPTAS.CA1V2J.P22.K.A22

/-- **A2_2b2.** Families of separated components inject into joint occurrences. -/
theorem a2_2b2_proof : A2_2b2 := a2_2b2_proof_cx

#print axioms a2_2b2_proof

end CritFPTAS.CA1V2J.P22.K.A22

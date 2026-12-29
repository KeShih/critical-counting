import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN, REVERSAL: reversed prefixes of the bare walk

Design report: `formalization/reports/SCGREEN-design.md` (node ids in brackets).

Source, `proof/forest.md` §1 lines 15–16: "All estimates can be applied in reverse to every simple
prefix. The probability mass of a prescribed live prefix of length `t` is at most `C d^{-t}`. In
reverse it has this mass up to a constant using an initial forbidden slot chosen among boundedly
many possibilities. Sum the exponential estimates over lengths `t ≤ n` and the `O_d(n)` reversed
starts. The distribution of the subsequent walk after this prefix does not enter the change of
direction. Forecasts on a prefix use the fresh continuation law from its stated history."
Consumers: forest.md (F2) "Reversal is allowed by the final argument of §1", §2.2 "Polynomial
exponential moments suffice, so the change to a reversed prefix is valid as in §1".

## The statement in Lean

The bare walk of a directed problem `P` (letter model, `bareRun`, mass `(d!·d)^{-t}` per word)
displays the vertex list `barePath P w` (newest first). For a nonnegative functional `Φ` of vertex
lists, [T-REV] bounds the mass of `Φ(reversed prefix)` at time `t+1` by `1/d` times the sum, over
the first reversed step `v → u` (`O_d(n)` choices), of the mass of `Φ` on the bare walk of the
directed problem `revProblem P h` (root `u`, vertex set `S ∖ {v}`, first step through the slots of
`u` entered from `v`: the "initial forbidden slot") at time `t`, with the start `v` appended as the
oldest vertex. No property of the continuation after the prefix is used.

* [REV-MASS] (path-mass identity): a live vertex list of length `t+1` from the root of `G[S]` is the
  bare prefix of exactly the words of total mass `d^{-t}` (each move selects a fixed slot with
  probability `1/d`; every `S`-neighbour other than the arrival vertex occupies exactly one slot).
* [REV-LIST]: the list-level reversal `l ↦ (tail l).reverse`, injective into the live lists of the
  reversed problems.

**Layout since the statement review (v2).** This module is sorry-free and keeps the proved list
layer. The word layer ([REV-MASS] `bare_path_mass`, [REV-LIST] `rev_list_le`, [T-REV]
`rev_mass_le`, and the new [REV-PRE] `barePath_wpre`) moved to `SCGreenNodes.lean`; the reversed
starts are now indexed by `h : P.GS.Adj v u`, so their number is at most `(d+1)|S|`
(`GS_degree_le`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks

/-! ### List layer -/

section list

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A reversed live prefix is a live prefix from its old head. -/
theorem isLive_reverse {a x : V} {l : List V} (hl : IsLive G a l) (hx : l.head? = some x) :
    IsLive G x l.reverse := by
  refine ⟨by rw [List.getLast?_reverse]; exact hx, List.nodup_reverse.2 hl.2.1, ?_⟩
  exact List.isChain_reverse.2 (hl.2.2.imp fun _ _ h => h.symm)

omit [Fintype V] [DecidableEq V] in
/-- Reversal preserves the vertex-start weight (it depends on the length only): reversed prefixes
have mass `d^{1-t}/(d+1)` (G4 GR-6). -/
theorem liveWt_reverse (d : ℕ) (l : List V) : liveWt d l.reverse = liveWt d l := by
  unfold liveWt; rw [List.length_reverse]

end list

end SCGreen
end CritFPTAS

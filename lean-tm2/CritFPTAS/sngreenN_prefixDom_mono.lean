import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN node [IM-MONO] `prefixDom_mono` (obligation `sngreen`)

Node proof of the frozen statement `CritFPTAS.SCGreen.prefixDom_mono` (`SCGreenNodes.lean`
line 153, frozen v2; design report `reports/SCGREEN-design.md` §11.5 row 6). Leaf node:
`may_assume` is empty and no hypothesis is added. `prefixDom_mono_proof` has, verbatim, the type of
the frozen statement (same section variables, same binders); the assembler binds
`prefixDom_mono := prefixDom_mono_proof` (the bare name is not declared here, so this file can be
imported next to `SCGreenNodes` for a type comparison).

Source (docstring of the frozen statement, clocks.md §1 "splice in the exterior"): "A display that
is live in `H ≤ G` has only `H`-live suffixes, so prefixes that are `G`-live but not `H`-live carry
no mass."

Proof. `IsLive` is monotone in the graph (`List.IsChain.imp` with `hHG`), so
`liveSet H a ⊆ liveSet G a` and `L ⊆ liveSet G a`. For a `G`-live prefix `τ`: if `τ` is `H`-live the
`H`-bound applies verbatim (the filtered sum and the bound do not mention the graph); otherwise no
`l ∈ L` extends `τ`, because a nonempty suffix of an `H`-live list is `H`-live
(`Walks.live_of_suffix`), so the filtered sum is `0 ≤ c·d^{-(|τ|-1)}`.

Reuse: `Walks.IsLive`, `Walks.liveSet`, `Walks.mem_liveSet` (WalksModel), `Walks.live_of_suffix`
(WalksDisp), `SCGreen.PrefixDom` (SCGreenDefs); Mathlib `List.IsChain.imp`,
`Finset.filter_false_of_mem`, `Finset.sum_empty`. Nothing new is defined.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section inter

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- `IsLive` is monotone in the graph: a live prefix of a subgraph `H ≤ G` is live in `G`
(same start, same vertices, and every consecutive pair is an `H`-edge, hence a `G`-edge). -/
lemma prefixDom_mono_isLive {H : SimpleGraph V} (hHG : H ≤ G) {a : V} {l : List V}
    (hl : IsLive H a l) : IsLive G a l :=
  ⟨hl.1, hl.2.1, hl.2.2.imp fun _ _ h => hHG h⟩

/-- **[IM-MONO] Prefix domination passes to supergraphs** (frozen statement `prefixDom_mono`,
`SCGreenNodes.lean` line 153, verbatim type). Source: "A display that is live in `H ≤ G` has only
`H`-live suffixes, so prefixes that are `G`-live but not `H`-live carry no mass." -/
theorem prefixDom_mono_proof {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) {a : V}
    {L : Finset (List V)} {μ : List V → ℝ} {c : ℝ} (h : PrefixDom H d a L μ c) :
    PrefixDom G d a L μ c := by
  obtain ⟨hc, hL, hμ, hpre⟩ := h
  have hLG : L ⊆ liveSet G a := fun l hl =>
    (mem_liveSet G).2 (prefixDom_mono_isLive hHG ((mem_liveSet H).1 (hL hl)))
  refine ⟨hc, hLG, hμ, fun τ hτ => ?_⟩
  by_cases hτH : τ ∈ liveSet H a
  · exact hpre τ hτH
  · -- `τ` is `G`-live, so it ends at `a` and is nonempty
    have hτne : τ ≠ [] := by
      intro hnil
      have h1 := ((mem_liveSet G).1 hτ).1
      simp [hnil] at h1
    -- no display of `L` extends `τ`: its suffix `τ` would be `H`-live
    have hempty : L.filter (fun l => τ <:+ l) = ∅ :=
      Finset.filter_false_of_mem fun l hl hs =>
        hτH ((mem_liveSet H).2 (live_of_suffix ((mem_liveSet H).1 (hL hl)) hs hτne))
    rw [hempty, Finset.sum_empty]
    exact mul_nonneg hc (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)

end inter

end SCGreen
end CritFPTAS

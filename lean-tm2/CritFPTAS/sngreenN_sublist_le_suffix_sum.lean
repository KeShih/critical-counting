/-
Node file for obligation `sngreen`, node [IM-SUFFIX] `sublist_le_suffix_sum` (a leaf: no assumed
nodes).

Proves `sublist_le_suffix_sum_proof`, whose statement is copied verbatim (including
`open Classical in` and the section `variable` line) from the frozen statement of
`sublist_le_suffix_sum` in `SCGreenNodes.lean` (v2, line 123). The bare name
`sublist_le_suffix_sum` is not declared here (to avoid a clash with an assembler that keeps the
frozen statement): in `sngreenFinal.lean` prove it by `sublist_le_suffix_sum_proof hL μ hμ zs`.

Proof. Swap the two sums. For a display `l ∈ L` that visits `z_0, …, z_k` in order, the suffix
`τ := l.drop (l.idxOf z_k)` (from the first occurrence of `z_k` in the newest-first list `l`, i.e.
the prefix of the walk up to its visit of `z_k`) is live (`Walks.live_of_suffix`), has head `z_k`
(`Walks.head_drop_idx`) and still visits `z_0, …, z_k` in order: `l.reverse = τ.reverse ++
(l.take i).reverse`, and `z_k ∉ l.take (l.idxOf z_k)` (`List.mem_take_iff_idxOf_lt`), so the last
visited vertex `z_k`, and hence the whole visit list, is matched inside `τ.reverse`. The summand of
`τ` is `μ l`; the other summands are `≥ 0` by `hμ`.

Reuse: `Walks.live_of_suffix` (WalksDisp), `Walks.head_drop_idx` (WalksLost), `Walks.mem_liveSet`
(WalksModel); core/Mathlib `List.sublist_append_iff`, `List.ofFn_succ_last`,
`List.mem_take_iff_idxOf_lt`, `List.take_append_drop`, `List.reverse_append`,
`List.eq_nil_or_concat`, `List.drop_suffix`, `Finset.sum_filter`, `Finset.sum_comm`,
`Finset.single_le_sum`, `Finset.sum_nonneg`.
-/
import CritFPTAS.SCGreenDefs

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section inter

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

omit [Fintype V] in
/-- If the chronological display `l.reverse` visits `zs` and then `z`, so does the chronological
display of the suffix of `l` starting at the first occurrence of `z` (newest first): the part of
`l.reverse` after that suffix does not contain `z`. -/
theorem sublist_le_suffix_sum_drop_idx {zs : List V} {z : V} {l : List V}
    (h : (zs ++ [z]).Sublist l.reverse) : (zs ++ [z]).Sublist (l.drop (l.idxOf z)).reverse := by
  have hz : z ∈ l := by
    have := h.subset (by simp : z ∈ zs ++ [z])
    simpa using this
  have hnot : z ∉ l.take (l.idxOf z) := fun hm =>
    (lt_irrefl _) ((List.mem_take_iff_idxOf_lt hz).1 hm)
  have e : l.reverse = (l.drop (l.idxOf z)).reverse ++ (l.take (l.idxOf z)).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rw [e] at h
  obtain ⟨r₁, r₂, hr, h₁, h₂⟩ := List.sublist_append_iff.1 h
  rcases List.eq_nil_or_concat r₂ with h0 | ⟨r, b, hb⟩
  · rw [h0, List.append_nil] at hr
    rw [hr]
    exact h₁
  · exfalso
    rw [hb, List.concat_eq_append, ← List.append_assoc] at hr
    have hzb : z = b := by
      have := congrArg List.getLast? hr
      simpa using this
    have hb2 : b ∈ (l.take (l.idxOf z)).reverse := h₂.subset (by rw [hb]; simp)
    rw [List.mem_reverse, ← hzb] at hb2
    exact hnot hb2

open Classical in
/-- **[IM-SUFFIX] From displays to prefixes** (v2), proved. Statement verbatim from
`SCGreenNodes.lean` (`sublist_le_suffix_sum`). -/
theorem sublist_le_suffix_sum_proof {a : V} {L : Finset (List V)} (hL : L ⊆ liveSet G a)
    (μ : List V → ℝ) (hμ : ∀ l ∈ L, 0 ≤ μ l) {k : ℕ} (zs : Fin (k + 1) → V) :
    ∑ l ∈ L, μ l * (if (List.ofFn zs).Sublist l.reverse then 1 else 0) ≤
      ∑ τ ∈ (liveSet G a).filter
          (fun τ => τ.head? = some (zs (Fin.last k)) ∧ (List.ofFn zs).Sublist τ.reverse),
        ∑ l ∈ L.filter (fun l => τ <:+ l), μ l := by
  rw [Finset.sum_congr rfl (fun τ _ => Finset.sum_filter _ _), Finset.sum_comm]
  refine Finset.sum_le_sum fun l hl => ?_
  have hll : IsLive G a l := (mem_liveSet G).1 (hL hl)
  have hterm : ∀ τ ∈ (liveSet G a).filter
      (fun τ => τ.head? = some (zs (Fin.last k)) ∧ (List.ofFn zs).Sublist τ.reverse),
      0 ≤ (if τ <:+ l then μ l else 0) := fun τ _ => by
    split_ifs
    · exact hμ l hl
    · exact le_refl 0
  split_ifs with hs
  · rw [mul_one]
    have hs' := hs
    rw [List.ofFn_succ_last] at hs'
    have hz : zs (Fin.last k) ∈ l := by
      have := hs'.subset (by simp : zs (Fin.last k) ∈
        (List.ofFn fun i : Fin k => zs i.castSucc) ++ [zs (Fin.last k)])
      simpa using this
    have hsuf : l.drop (l.idxOf (zs (Fin.last k))) <:+ l := List.drop_suffix _ _
    have hhead : (l.drop (l.idxOf (zs (Fin.last k)))).head? = some (zs (Fin.last k)) :=
      head_drop_idx hz
    have hne : l.drop (l.idxOf (zs (Fin.last k))) ≠ [] := by
      intro h0
      rw [h0] at hhead
      simp at hhead
    have hlive := live_of_suffix hll hsuf hne
    have hsub : (List.ofFn zs).Sublist (l.drop (l.idxOf (zs (Fin.last k)))).reverse := by
      rw [List.ofFn_succ_last]
      exact sublist_le_suffix_sum_drop_idx hs'
    have hmem : l.drop (l.idxOf (zs (Fin.last k))) ∈ (liveSet G a).filter
        (fun τ => τ.head? = some (zs (Fin.last k)) ∧ (List.ofFn zs).Sublist τ.reverse) :=
      Finset.mem_filter.2 ⟨(mem_liveSet G).2 hlive, hhead, hsub⟩
    have := Finset.single_le_sum hterm hmem
    rw [if_pos hsuf] at this
    exact this
  · rw [mul_zero]
    exact Finset.sum_nonneg hterm

end inter

end SCGreen
end CritFPTAS

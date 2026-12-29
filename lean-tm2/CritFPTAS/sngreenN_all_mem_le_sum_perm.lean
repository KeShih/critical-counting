import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN node [IM-PERM] `all_mem_le_sum_perm` (obligation `sngreen`)

Leaf node of `SCGreenNodes.lean` (frozen v2, line 136). The theorem `all_mem_le_sum_perm_proof`
below has, verbatim, the frozen statement of `all_mem_le_sum_perm` (same `variable` line, same
`open Classical in`).

Proof. If some `ys i ∉ l` the left side is `0` and every summand is `≥ 0`. Otherwise let
`m := l.reverse.filter (· ∈ range ys)`. Then `m <+ l.reverse` (`List.filter_sublist`), `m` is
nodup, and its members are exactly the values of `ys`; so `m ~ List.ofFn ys`
(`List.perm_of_nodup_nodup_toFinset_eq`, `List.nodup_ofFn`), `|m| = k`, and the map
`j ↦ (the index i with ys i = m[j])` is an injective, hence bijective, self-map `σ` of `Fin k`
with `List.ofFn (ys ∘ σ) = m`. The summand of `σ` is `1` (`Finset.single_le_sum`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

/-- [IM-PERM] helper. A nodup list `m` whose members are exactly the values of an injective
`ys : Fin k → α` is `List.ofFn (ys ∘ σ)` for some permutation `σ` of `Fin k`. -/
theorem all_mem_le_sum_perm_exists_perm {α : Type*} {k : ℕ} (ys : Fin k → α)
    (hys : Function.Injective ys) (m : List α) (hm : m.Nodup)
    (hmem : ∀ x, x ∈ m ↔ ∃ i, ys i = x) :
    ∃ σ : Equiv.Perm (Fin k), List.ofFn (ys ∘ σ) = m := by
  classical
  have hperm : m.Perm (List.ofFn ys) := by
    apply List.perm_of_nodup_nodup_toFinset_eq hm (List.nodup_ofFn.mpr hys)
    ext x
    simp [hmem, List.mem_ofFn]
  have hlen : m.length = k := by simpa using hperm.length_eq
  have hex : ∀ j : Fin k, ∃ i, ys i = m.get (Fin.cast hlen.symm j) :=
    fun j => (hmem _).1 (List.get_mem _ _)
  choose f hf using hex
  have finj : Function.Injective f := by
    intro j j' h
    have h' : m.get (Fin.cast hlen.symm j) = m.get (Fin.cast hlen.symm j') := by
      rw [← hf, ← hf, h]
    exact Fin.cast_injective _ ((List.Nodup.get_inj_iff hm).1 h')
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj), ?_⟩
  apply List.ext_get
  · simp [hlen]
  · intro n h1 h2
    simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply,
      Equiv.ofBijective_apply]
    have := hf ⟨n, by simpa using h1⟩
    simpa [List.get_eq_getElem] using this

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

open Classical in
/-- **[IM-PERM]** A nodup display containing all of the distinct `ys i` visits them in exactly one
chronological order, so the indicator of `{all ys i ∈ l}` is at most the sum over orders
(clocks.md line 12: "sum over ordered `k`-tuples of distinct visited vertices. For each of the two
visit orders …"). -/
theorem all_mem_le_sum_perm_proof {k : ℕ} (ys : Fin k → V) (hys : Function.Injective ys) (l : List V)
    (hl : l.Nodup) :
    (if ∀ i, ys i ∈ l then (1 : ℝ) else 0) ≤
      ∑ σ : Equiv.Perm (Fin k), (if (List.ofFn (ys ∘ σ)).Sublist l.reverse then 1 else 0) := by
  have hnn : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      (0 : ℝ) ≤ (if (List.ofFn (ys ∘ σ)).Sublist l.reverse then 1 else 0) := by
    intro σ _
    split_ifs <;> norm_num
  by_cases hall : ∀ i, ys i ∈ l
  · rw [if_pos hall]
    set m := l.reverse.filter (fun x => decide (∃ i, ys i = x)) with hm_def
    have hmsub : m.Sublist l.reverse := List.filter_sublist
    have hmnd : m.Nodup := hmsub.nodup (List.nodup_reverse.mpr hl)
    have hmem : ∀ x, x ∈ m ↔ ∃ i, ys i = x := by
      intro x
      simp only [m, List.mem_filter, List.mem_reverse, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · rintro ⟨i, rfl⟩
        exact ⟨hall i, i, rfl⟩
    obtain ⟨σ, hσ⟩ := all_mem_le_sum_perm_exists_perm ys hys m hmnd hmem
    have h1 : (if (List.ofFn (ys ∘ σ)).Sublist l.reverse then (1 : ℝ) else 0) = 1 := by
      rw [if_pos (hσ ▸ hmsub)]
    calc (1 : ℝ) = _ := h1.symm
      _ ≤ _ := Finset.single_le_sum hnn (Finset.mem_univ σ)
  · rw [if_neg hall]
    exact Finset.sum_nonneg hnn

end

end SCGreen
end CritFPTAS

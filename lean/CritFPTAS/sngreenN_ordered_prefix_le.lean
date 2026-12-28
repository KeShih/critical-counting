import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN node [IM-ORD-PRE] `ordered_prefix_le` (obligation `sngreen`, node 2)

Design report: `formalization/reports/SCGREEN-design.md` §11.5 row 2. Frozen statement:
`SCGreenNodes.lean` (v2) line 111, copied verbatim below as `ordered_prefix_le_proof`.

Proof (clocks.md line 12, "Cutting `τ` at the visits gives simple paths `a → y₀ → ⋯ → y_k`"):
induction on `k`, generalizing the start `a`. A live prefix `τ` from `a` with head `y_k` whose
chronological order passes `y₀, y₁, …, y_k` is cut at `i = τ.idxOf y₀`, exactly as in
`Walks.prefix_pair_le`: `τ.drop i` is a simple path `y₀ → a` (a member of `pl G y₀ a`), and
`τ.take (i+1)` is a live prefix from `y₀` with head `y_k` passing `y₁, …, y_k` in order (the
earlier part of the chronological list contains no `y₀` by `Nodup`). The weights multiply, the
cut is injective (`τ = (τ.take (i+1)).dropLast ++ τ.drop i`), so the sum is at most
`G(y₀, a) · Σ_{τ'} d^{-(|τ'|-1)} ≤ G(a, y₀) · chainW y₀ k (Fin.tail ys)`.

Reused (exact names): `Walks.sum_le_of_inj`, `Walks.greenFn_eq_pl`, `Walks.mem_pl`, `Walks.pl`,
`Walks.wd`, `Walks.wd_nonneg`, `Walks.greenFn_symm`, `Walks.greenFn_nonneg`,
`Walks.live_of_suffix`, `Walks.head_drop_idx`, `Walks.mem_liveSet`, `Walks.IsLive`, and the split
and injectivity argument of `Walks.prefix_pair_le` (WalksLost); core `List.sublist_append_iff`,
`List.ofFn_succ`, `List.getElem_idxOf`, `List.idxOf_lt_length_iff`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

omit [Fintype V] in
/-- In a nodup list the entry at position `i` does not occur after position `i`. -/
lemma ordered_prefix_le_not_mem_drop {τ : List V} (hnd : τ.Nodup) {i : ℕ} (hi : i < τ.length) :
    τ[i] ∉ τ.drop (i + 1) := by
  intro hm
  obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.1 hm
  rw [List.getElem_drop] at hji
  have hj' : i + 1 + j < τ.length := by rw [List.length_drop] at hj; omega
  have := (hnd.getElem_inj_iff (i := i + 1 + j) (j := i) (hi := hj') (hj := hi)).1 hji
  omega

omit [Fintype V] in
/-- If `y :: rest` is a chronological sublist of the nodup `τ` (newest first), then `rest` is a
chronological sublist of the part `τ.take (τ.idxOf y + 1)` from the visit of `y` on. -/
lemma ordered_prefix_le_sub_take {τ : List V} (hnd : τ.Nodup) {y : V} {rest : List V}
    (h : (y :: rest).Sublist τ.reverse) :
    rest.Sublist (τ.take (τ.idxOf y + 1)).reverse := by
  have hy : y ∈ τ := List.mem_reverse.1 (h.subset List.mem_cons_self)
  have hi : τ.idxOf y < τ.length := List.idxOf_lt_length_iff.2 hy
  have hτi : τ[τ.idxOf y] = y := List.getElem_idxOf hi
  have e : τ.reverse = (τ.drop (τ.idxOf y + 1)).reverse ++ (τ.take (τ.idxOf y + 1)).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rw [e] at h
  obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := List.sublist_append_iff.1 h
  cases l₁ with
  | nil =>
    rw [List.nil_append] at hl
    rw [← hl] at h₂
    exact (List.sublist_cons_self y rest).trans h₂
  | cons z l₁' =>
    rw [List.cons_append, List.cons.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    have hm : y ∈ τ.drop (τ.idxOf y + 1) :=
      List.mem_reverse.1 (h₁.subset List.mem_cons_self)
    have hn := ordered_prefix_le_not_mem_drop hnd hi
    rw [hτi] at hn
    exact absurd hm hn

open Classical in
/-- **[IM-ORD-PRE] Visit-order bound, prefix form** (proof of the frozen statement
`ordered_prefix_le`, SCGreenNodes.lean line 111; type copied verbatim). -/
theorem ordered_prefix_le_proof (hd : 1 ≤ d) (a : V) {k : ℕ} (ys : Fin (k + 1) → V) :
    ∑ τ ∈ (liveSet G a).filter
        (fun τ => τ.head? = some (ys (Fin.last k)) ∧ (List.ofFn ys).Sublist τ.reverse),
      ((d : ℝ)⁻¹) ^ (τ.length - 1) ≤ chainW G d a (k + 1) ys := by
  induction k generalizing a with
  | zero =>
    show _ ≤ greenFn G d a (ys 0) * 1
    rw [mul_one, greenFn_symm G d a (ys 0), greenFn_eq_pl]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => wd_nonneg d l
    intro τ hτ
    rw [Finset.mem_filter] at hτ
    exact Finset.mem_filter.2 ⟨hτ.1, hτ.2.1⟩
  | succ k ih =>
    set y₀ := ys 0 with hy₀
    set S := (liveSet G a).filter
        (fun τ => τ.head? = some (ys (Fin.last (k + 1))) ∧ (List.ofFn ys).Sublist τ.reverse)
    set B := (liveSet G y₀).filter
        (fun τ => τ.head? = some (Fin.tail ys (Fin.last k)) ∧
          (List.ofFn (Fin.tail ys)).Sublist τ.reverse)
    have hofn : List.ofFn ys = y₀ :: List.ofFn (Fin.tail ys) := List.ofFn_succ (f := ys)
    set φ : List V → List V × List V := fun τ => (τ.drop (τ.idxOf y₀), τ.take (τ.idxOf y₀ + 1))
    -- the cut lands in `pl G y₀ a ×ˢ B`, and the weight factorizes
    have hmem : ∀ τ ∈ S, φ τ ∈ pl G y₀ a ×ˢ B ∧
        ((d : ℝ)⁻¹) ^ (τ.length - 1) =
          wd d (φ τ).1 * ((d : ℝ)⁻¹) ^ ((φ τ).2.length - 1) := by
      intro τ hτ
      simp only [S, Finset.mem_filter, mem_liveSet] at hτ
      obtain ⟨hl, hh, hsub⟩ := hτ
      rw [hofn] at hsub
      have hy : y₀ ∈ τ := List.mem_reverse.1 (hsub.subset List.mem_cons_self)
      set i := τ.idxOf y₀ with hi_def
      have hi : i < τ.length := List.idxOf_lt_length_iff.2 hy
      have hτi : τ[i] = y₀ := List.getElem_idxOf hi
      have hdrop_ne : τ.drop i ≠ [] := by simp; omega
      have hdrop : IsLive G a (τ.drop i) := live_of_suffix hl (List.drop_suffix _ _) hdrop_ne
      have hdh : (τ.drop i).head? = some y₀ := head_drop_idx hy
      have htake : IsLive G y₀ (τ.take (i + 1)) := by
        refine ⟨?_, hl.2.1.sublist (List.take_sublist _ _), hl.2.2.take _⟩
        rw [List.getLast?_take, if_neg (by omega), show i + 1 - 1 = i by omega,
          List.getElem?_eq_getElem hi, hτi]
        rfl
      have hth : (τ.take (i + 1)).head? = some (Fin.tail ys (Fin.last k)) := by
        rw [List.head?_take, if_neg (by omega), hh]
        simp [Fin.tail]
      have hts : (List.ofFn (Fin.tail ys)).Sublist (τ.take (i + 1)).reverse :=
        ordered_prefix_le_sub_take hl.2.1 hsub
      refine ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.2 ⟨(mem_liveSet G).2 hdrop, hdh⟩
      · exact Finset.mem_filter.2 ⟨(mem_liveSet G).2 htake, hth, hts⟩
      · simp only [φ, wd, List.length_take, List.length_drop]
        rw [← pow_add]
        congr 1
        omega
    have hinj : ∀ τ ∈ S, ∀ τ' ∈ S, φ τ = φ τ' → τ = τ' := by
      intro τ hτ τ' hτ' h
      simp only [φ, Prod.mk.injEq] at h
      have e : ∀ x : List V, x ∈ S →
          x = (x.take (x.idxOf y₀ + 1)).dropLast ++ x.drop (x.idxOf y₀) := by
        intro x hx
        have hsub := (Finset.mem_filter.1 hx).2.2
        rw [hofn] at hsub
        have hx' : y₀ ∈ x := List.mem_reverse.1 (hsub.subset List.mem_cons_self)
        have hi : x.idxOf y₀ < x.length := List.idxOf_lt_length_iff.2 hx'
        rw [List.take_add_one, List.getElem?_eq_getElem hi]
        simp only [Option.toList_some, List.dropLast_concat, List.take_append_drop]
      rw [e τ hτ, e τ' hτ', h.1, h.2]
    calc ∑ τ ∈ S, ((d : ℝ)⁻¹) ^ (τ.length - 1)
        ≤ ∑ x ∈ pl G y₀ a ×ˢ B, wd d x.1 * ((d : ℝ)⁻¹) ^ (x.2.length - 1) :=
          sum_le_of_inj φ (fun x _ => mul_nonneg (wd_nonneg d _) (by positivity))
            (fun τ hτ => (hmem τ hτ).1) hinj (fun τ hτ => le_of_eq (hmem τ hτ).2)
      _ = greenFn G d y₀ a * ∑ σ ∈ B, ((d : ℝ)⁻¹) ^ (σ.length - 1) := by
          rw [Finset.sum_product, greenFn_eq_pl, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
      _ ≤ greenFn G d a y₀ * chainW G d y₀ (k + 1) (Fin.tail ys) := by
          rw [greenFn_symm G d y₀ a]
          exact mul_le_mul_of_nonneg_left (ih y₀ (Fin.tail ys)) (greenFn_nonneg G d a y₀)
      _ = chainW G d a (k + 1 + 1) ys := rfl

end

end SCGreen
end CritFPTAS

#print axioms CritFPTAS.SCGreen.ordered_prefix_le_proof

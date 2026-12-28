import CritFPTAS.SCWordsLocal

/-!
# SC-WORDS node proofs: W9-SORT (`witness_sorted`) and W9-INJ (`sortedIn_card`)

Obligation `scwords`. Node proof file: imports the sorry-free module `SCWordsLocal` only (never the
skeleton `SCWordsNodes`). The two theorems `N.witness_sorted`, `N.sortedIn_card` have the frozen
statements of `SCWordsNodes.lean` verbatim. Design log: `reports/SCWORDS-design.md`.

Reused (exact names): Mathlib `Finset.min'`, `Finset.min'_mem`, `Finset.min'_le`,
`List.mem_filterMap`, `List.pairwise_cons`, `Multiset.coe_sort`, `List.mergeSort_eq_self`,
`Set.ncard_le_ncard`, `Set.ncard_coe_finset`, `Finset.card_image_le`.
-/

namespace CritFPTAS.SC.Words.N

open Finset

/-- The least-witness rule is monotone along spans with ordered left ends. -/
theorem witOf_mono {g : ℕ} {P : Finset ℕ} {sp sp' : ℕ × ℕ} (h1 : sp.1 ≤ sp'.1)
    {o o' : ℕ} (ho : witOf g P sp = some o) (ho' : witOf g P sp' = some o') : o ≤ o' := by
  unfold witOf at ho ho'
  split_ifs at ho with hn
  split_ifs at ho' with hn'
  simp only [Option.some.injEq] at ho ho'
  subst ho ho'
  by_contra hlt
  rw [not_le] at hlt
  have hm' := Finset.min'_mem _ hn'
  rw [Finset.mem_filter] at hm'
  have hm := Finset.min'_mem _ hn
  rw [Finset.mem_filter] at hm
  have hin : (P.filter (InEnl g sp')).min' hn' ∈ P.filter (InEnl g sp) := by
    rw [Finset.mem_filter]
    refine ⟨hm'.1, ?_, ?_⟩
    · exact le_trans h1 hm'.2.1
    · exact le_trans hlt.le hm.2.2
  have := Finset.min'_le _ _ hin
  omega

/-- The witness of a span with a nonempty enlargement exists and lies in `P`. -/
theorem witOf_some {g : ℕ} {P : Finset ℕ} {sp : ℕ × ℕ} (h : (P.filter (InEnl g sp)).Nonempty) :
    ∃ o, witOf g P sp = some o ∧ o ∈ P := by
  refine ⟨(P.filter (InEnl g sp)).min' h, by unfold witOf; rw [dif_pos h], ?_⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1

/-- **W9-SORT** (frozen statement of `SCWordsNodes.lean`, verbatim). -/
theorem witness_sorted (g : ℕ) (P : Finset ℕ) (r : ℕ) : witnessLists g P r ⊆ SortedIn P r := by
  rintro L ⟨sps, hlen, hord, hwit, rfl⟩
  subst hlen
  induction sps with
  | nil => exact ⟨rfl, List.Pairwise.nil, fun x hx => by simp at hx⟩
  | cons sp rest ih =>
    rw [List.pairwise_cons] at hord
    obtain ⟨o, ho, hoP⟩ := witOf_some (hwit sp List.mem_cons_self)
    obtain ⟨ih1, ih2, ih3⟩ := ih hord.2 (fun sp' h => hwit sp' (List.mem_cons_of_mem _ h))
    have hfm : (sp :: rest).filterMap (witOf g P) = o :: rest.filterMap (witOf g P) := by
      simp [ho]
    rw [hfm]
    refine ⟨by simp [ih1], ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih2⟩
      obtain ⟨sp', hsp', hx'⟩ := List.mem_filterMap.mp hx
      exact witOf_mono (hord.1 sp' hsp').1 ho hx'
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hoP
      · exact ih3 x hx

/-- **W9-INJ** (frozen statement of `SCWordsNodes.lean`, verbatim). -/
theorem sortedIn_card (P : Finset ℕ) (r : ℕ) :
    (SortedIn P r).Finite ∧ (SortedIn P r).ncard ≤ Fintype.card (Sym P r) := by
  classical
  set φ : Sym P r → List ℕ := fun s => ((s : Multiset P).map Subtype.val).sort (· ≤ ·) with hφ
  have hsub : SortedIn P r ⊆ ↑(Finset.univ.image φ) := by
    rintro L ⟨hlen, hsort, hmem⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine ⟨⟨((L.attach.map fun x => (⟨x.1, hmem x.1 x.2⟩ : P)) : Multiset P), by simp [hlen]⟩, ?_⟩
    rw [hφ]
    simp only
    have hm : (((L.attach.map fun x => (⟨x.1, hmem x.1 x.2⟩ : P)) : Multiset P).map
        Subtype.val) = (L : Multiset ℕ) := by
      rw [Multiset.map_coe, List.map_map]
      congr 1
      conv_rhs => rw [← List.attach_map_subtype_val L]
      rfl
    show Multiset.sort (Multiset.map Subtype.val
      ((L.attach.map fun x => (⟨x.1, hmem x.1 x.2⟩ : P)) : Multiset P)) (· ≤ ·) = L
    rw [hm, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hsort
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc (SortedIn P r).ncard ≤ (↑(Finset.univ.image φ) : Set (List ℕ)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.image φ).card := Set.ncard_coe_finset _
    _ ≤ (Finset.univ : Finset (Sym P r)).card := Finset.card_image_le
    _ = Fintype.card (Sym P r) := Finset.card_univ

end CritFPTAS.SC.Words.N

import CritFPTAS.SCWordsRun

/-!
# SC-WORDS node proof: L-RUN (`l_run`)

Obligation `scwords`. Node proof file: imports the sorry-free module `SCWordsRun` only (never the
skeleton). `N.l_run` has the frozen statement of `SCWordsNodes.lean` verbatim.

Proof. (A) The configurations agreeing with `τ` off the path are `τ ∪ ξ` with `ξ` a subset of the path
such that `τ ∪ ξ` is independent (`I ↦ I ∩ X`, `ξ ↦ τ ∪ ξ`), and `λ^{|I|} = λ^{|τ|}λ^{|ξ|}`. (B) The sum
`Σ_ξ λ^{|ξ|}` over those `ξ` satisfies the path recurrence `Z(b::c::r) = Z(c::r) + act(b)·Z(r)` of
`pathZb` (`words.md:104`: "the path recurrence `Z_b=Z_{b-1}+λ_c Z_{b-2}`"): split on whether the first
pivot is occupied; if it is, it must be unblocked, its successor is vacant, and (induced path) it sees
no later pivot.

Reused (exact names): `CritFPTAS.{IsIndep, indepSets}`; Mathlib `Finset.sum_nbij'`,
`Finset.sum_powerset_insert`, `Finset.card_sdiff_add_card_inter`, `Finset.sdiff_union_inter`.
-/

namespace CritFPTAS.SC.Words.N

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem ip_tail {x : V} {l : List V} (h : InducedPath G (x :: l)) : InducedPath G l := by
  obtain ⟨hnd, hadj⟩ := h
  refine ⟨(List.nodup_cons.mp hnd).2, fun i j hi hj => ?_⟩
  have := hadj (i + 1) (j + 1) (by simp; omega) (by simp; omega)
  simp only [List.getElem_cons_succ] at this
  rw [this]; omega

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem ip_adj {x y : V} {l : List V} (h : InducedPath G (x :: y :: l)) : G.Adj x y := by
  have := (h.2 0 1 (by simp) (by simp)).mpr (Or.inl rfl)
  simpa using this

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem ip_nonadj {x y : V} {l : List V} (h : InducedPath G (x :: y :: l)) :
    ∀ z ∈ l, ¬ G.Adj x z := by
  intro z hz hxz
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  have := (h.2 0 (j + 2) (by simp) (by simp; omega)).mp (by simpa using hxz)
  omega

/-- The summand: `λ^{|ξ|}` if `τ ∪ ξ` is independent. -/
noncomputable def gS (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (τ ξ : Finset V) : ℝ :=
  if IsIndep G (τ ∪ ξ) then lam ^ ξ.card else 0

omit [DecidableRel G.Adj] in
theorem indep_insert_iff {τ ξ : Finset V} {x : V} (hxτ : x ∉ τ)
    (hnad : ∀ z ∈ ξ, ¬ G.Adj x z) :
    IsIndep G (τ ∪ insert x ξ) ↔ IsIndep G (τ ∪ ξ) ∧ ¬ ∃ z ∈ τ, G.Adj x z := by
  constructor
  · intro h
    refine ⟨fun a ha b hb => h a ?_ b ?_, ?_⟩
    · rcases mem_union.mp ha with h' | h'
      · exact mem_union_left _ h'
      · exact mem_union_right _ (mem_insert_of_mem h')
    · rcases mem_union.mp hb with h' | h'
      · exact mem_union_left _ h'
      · exact mem_union_right _ (mem_insert_of_mem h')
    · rintro ⟨z, hz, hxz⟩
      exact h x (mem_union_right _ (mem_insert_self x ξ)) z (mem_union_left _ hz) hxz
  · rintro ⟨h, hb⟩ a ha b hb'
    have hx : ∀ c ∈ τ ∪ ξ, ¬ G.Adj x c := by
      intro c hc hxc
      rcases mem_union.mp hc with h' | h'
      · exact hb ⟨c, h', hxc⟩
      · exact hnad c h' hxc
    have hmem : ∀ c ∈ τ ∪ insert x ξ, c = x ∨ c ∈ τ ∪ ξ := by
      intro c hc
      rcases mem_union.mp hc with h' | h'
      · exact Or.inr (mem_union_left _ h')
      · rcases mem_insert.mp h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (mem_union_right _ h'')
    rcases hmem a ha with rfl | ha'
    · rcases hmem b hb' with rfl | hb''
      · exact G.irrefl
      · exact hx b hb''
    · rcases hmem b hb' with rfl | hb''
      · exact fun hab => hx a ha' hab.symm
      · exact h a ha' b hb''

/-- (B): the path recurrence. -/
theorem path_sum (d : ℕ) (τ : Finset V) (hτ : IsIndep G τ) :
    ∀ ys : List V, InducedPath G ys → Disjoint τ ys.toFinset →
      ∑ ξ ∈ ys.toFinset.powerset, gS G (lamc d) τ ξ = pathZb d (blockedPat G ys τ)
  | [], _, _ => by
    simp [gS, pathZb, blockedPat, hτ]
  | [x], _, hdis => by
    have hxτ : x ∉ τ := fun h => disjoint_left.mp hdis h (by simp)
    have hins : ([x] : List V).toFinset = insert x ∅ := by simp
    rw [hins, sum_powerset_insert (notMem_empty x)]
    simp only [powerset_empty, sum_singleton]
    have h0 : gS G (lamc d) τ ∅ = 1 := by simp [gS, hτ]
    have h1 : gS G (lamc d) τ (insert x ∅) = act d (decide (∃ z ∈ τ, G.Adj x z)) := by
      have hiff := indep_insert_iff (G := G) (ξ := ∅) hxτ (by simp)
      unfold gS act
      by_cases hb : ∃ z ∈ τ, G.Adj x z
      · have hn : ¬ IsIndep G (τ ∪ insert x ∅) := fun h => (hiff.mp h).2 hb
        rw [if_neg hn, decide_eq_true hb, if_pos rfl]
      · have hp : IsIndep G (τ ∪ insert x ∅) := hiff.mpr ⟨by simpa using hτ, hb⟩
        rw [if_pos hp, decide_eq_false hb]
        simp
    rw [h0, h1]
    simp [blockedPat, pathZb]
  | x :: y :: rest, hP, hdis => by
    have hnd := hP.1
    have hx_notin : x ∉ (y :: rest).toFinset := by
      simpa using (List.nodup_cons.mp hnd).1
    have hy_notin : y ∉ rest.toFinset := by
      simpa using (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hxτ : x ∉ τ := fun h => disjoint_left.mp hdis h (by simp)
    have hdis1 : Disjoint τ (y :: rest).toFinset :=
      disjoint_of_subset_right (by intro z hz; simp at hz ⊢; tauto) hdis
    have hdis2 : Disjoint τ rest.toFinset :=
      disjoint_of_subset_right (by intro z hz; simp at hz ⊢; tauto) hdis
    have hP1 := ip_tail hP
    have hP2 := ip_tail hP1
    have ih1 := path_sum d τ hτ (y :: rest) hP1 hdis1
    have ih2 := path_sum d τ hτ rest hP2 hdis2
    have hxy := ip_adj hP
    have hxr := ip_nonadj hP
    have e1 : (x :: y :: rest).toFinset = insert x (y :: rest).toFinset := by simp
    have e2 : (y :: rest).toFinset = insert y rest.toFinset := by simp
    rw [e1, sum_powerset_insert hx_notin, ih1]
    -- the terms with `x` occupied
    have hsec : ∑ ξ ∈ (y :: rest).toFinset.powerset, gS G (lamc d) τ (insert x ξ) =
        act d (decide (∃ z ∈ τ, G.Adj x z)) * pathZb d (blockedPat G rest τ) := by
      rw [e2, sum_powerset_insert hy_notin, ← ih2, mul_sum]
      have hzero : ∀ ξ ∈ rest.toFinset.powerset, gS G (lamc d) τ (insert x (insert y ξ)) = 0 := by
        intro ξ _
        unfold gS
        rw [if_neg]
        intro h
        exact h x (mem_union_right _ (mem_insert_self _ _)) y
          (mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))) hxy
      rw [sum_congr rfl hzero, sum_const_zero, add_zero]
      refine sum_congr rfl (fun ξ hξ => ?_)
      have hξr : ξ ⊆ rest.toFinset := mem_powerset.mp hξ
      have hnad : ∀ z ∈ ξ, ¬ G.Adj x z := fun z hz => hxr z (by simpa using hξr hz)
      have hxξ : x ∉ ξ := fun h => hx_notin (by
        have := hξr h; simp at this ⊢; tauto)
      have hiff := indep_insert_iff hxτ hnad
      unfold gS act
      rw [card_insert_of_notMem hxξ]
      by_cases hb : ∃ z ∈ τ, G.Adj x z
      · have hn : ¬ IsIndep G (τ ∪ insert x ξ) := fun h => (hiff.mp h).2 hb
        rw [if_neg hn, decide_eq_true hb, if_pos rfl, zero_mul]
      · rw [decide_eq_false hb]
        simp only [Bool.false_eq_true, if_false]
        by_cases hi : IsIndep G (τ ∪ ξ)
        · rw [if_pos (hiff.mpr ⟨hi, hb⟩), if_pos hi, pow_succ]
          ring
        · rw [if_neg (fun h => hi (hiff.mp h).1), if_neg hi, mul_zero]
    rw [hsec]
    simp only [blockedPat, List.map_cons, pathZb]

/-- **L-RUN** (frozen statement of `SCWordsNodes.lean`, verbatim). -/
theorem l_run {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S : Finset V) (xs : List V) (hP : InducedPath G xs) (hxs : ∀ x ∈ xs, x ∈ S)
    (τ : Finset V) (hτ : τ ∈ indepSets G (S \ xs.toFinset)) :
    condSum G (lamc d) S xs τ = lamc d ^ τ.card * pathZb d (blockedPat G xs τ) := by
  set X := xs.toFinset with hX
  have hτS : τ ⊆ S \ X := mem_powerset.mp (mem_filter.mp hτ).1
  have hτi : IsIndep G τ := (mem_filter.mp hτ).2
  have hτX : Disjoint τ X := disjoint_of_subset_left hτS sdiff_disjoint
  have hXS : X ⊆ S := fun x hx => hxs x (by simpa [hX] using hx)
  -- (A) the bijection `I ↦ I ∩ X`
  have hA : condSum G (lamc d) S xs τ =
      ∑ ξ ∈ X.powerset.filter (fun ξ => IsIndep G (τ ∪ ξ)), lamc d ^ τ.card * lamc d ^ ξ.card := by
    unfold condSum
    rw [← hX]
    refine sum_nbij' (fun I => I ∩ X) (fun ξ => τ ∪ ξ) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      obtain ⟨hI1, hI2⟩ := mem_filter.mp hI
      obtain ⟨hIS, hII⟩ := mem_filter.mp hI1
      refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩
      have hsub : τ ∪ I ∩ X ⊆ I := by
        rw [← hI2]; exact union_subset sdiff_subset inter_subset_left
      exact fun a ha b hb => hII a (hsub ha) b (hsub hb)
    · intro ξ hξ
      obtain ⟨hξ1, hξ2⟩ := mem_filter.mp hξ
      have hξX : ξ ⊆ X := mem_powerset.mp hξ1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset (hτS.trans sdiff_subset) (hξX.trans hXS)), hξ2⟩, ?_⟩
      rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hτX, sdiff_eq_empty_iff_subset.mpr hξX,
        union_empty]
    · intro I hI
      obtain ⟨-, hI2⟩ := mem_filter.mp hI
      show τ ∪ I ∩ X = I
      rw [← hI2, sdiff_union_inter]
    · intro ξ hξ
      have hξX : ξ ⊆ X := mem_powerset.mp (mem_filter.mp hξ).1
      show (τ ∪ ξ) ∩ X = ξ
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hτX, empty_union,
        inter_eq_left.mpr hξX]
    · intro I hI
      obtain ⟨-, hI2⟩ := mem_filter.mp hI
      rw [← pow_add, ← hI2, card_sdiff_add_card_inter]
  rw [hA, ← mul_sum]
  congr 1
  rw [sum_filter]
  exact path_sum d τ hτi xs hP hτX

end CritFPTAS.SC.Words.N

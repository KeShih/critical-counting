import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `pi_count_ident` (`proof/words.md:15`; ported from `Probe3W3XGraph.lean` sha256 `575e192d…`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset CritFPTAS.SC.Phi

private theorem identP_symm {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) {i j : ℕ}
    (h : identP G v i j) : identP G v j i := by
  obtain ⟨hne, h | ⟨x, hx1, hx2, hx3⟩⟩ := h
  · exact ⟨Ne.symm hne, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
  · refine ⟨Ne.symm hne, Or.inr ⟨x, hx2, hx1, ?_⟩⟩
    rintro (h | h)
    · exact hx3 (Or.inr h)
    · exact hx3 (Or.inl h)

private theorem card_partnersBare_le {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hOK : BarePathOK P w) (j : ℕ) :
    (partnersBare P w j).card ≤ (d + 1) + (d + 1) * (d + 1) := by
  obtain ⟨_, _, hinj, _⟩ := hOK
  set nb : V → Finset V := fun x => P.GS.neighborFinset x
  set S : Finset V := nb (bareVtx P w j) ∪ (nb (bareVtx P w j)).biUnion nb with hS
  have hmaps : Set.MapsTo (bareVtx P w) (partnersBare P w j : Set ℕ) (S : Set V) := by
    intro i hi
    simp only [partnersBare, coe_filter, mem_range] at hi
    obtain ⟨-, h | ⟨x, hx1, hx2, -⟩⟩ := hi.2
    · simp only [hS, coe_union, Set.mem_union, mem_coe, nb, SimpleGraph.mem_neighborFinset]
      exact Or.inl h.2.symm
    · simp only [hS, coe_union, Set.mem_union, mem_coe, mem_biUnion, nb,
        SimpleGraph.mem_neighborFinset]
      exact Or.inr ⟨x, hx2, hx1.symm⟩
  have hInjOn : Set.InjOn (bareVtx P w) (partnersBare P w j : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_coe.mp ha
    have hb' := Finset.mem_coe.mp hb
    simp only [partnersBare, mem_filter, mem_range] at ha' hb'
    exact hinj a b (by omega) (by omega) hab
  refine le_trans (card_le_card_of_injOn (bareVtx P w) hmaps hInjOn) ?_
  refine le_trans (card_union_le _ _) ?_
  have hdeg : ∀ x : V, (nb x).card ≤ d + 1 := fun x => by
    simp only [nb, SimpleGraph.card_neighborFinset_eq_degree]
    exact P.GS_degree_le x
  have h1 := hdeg (bareVtx P w j)
  have h2 : ((nb (bareVtx P w j)).biUnion nb).card ≤ (d + 1) * (d + 1) := by
    refine le_trans card_biUnion_le ?_
    refine le_trans (Finset.sum_le_sum fun x _ => hdeg x) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ h1
  omega

/-- Proof of node `pi_count_ident` (`proof/words.md:15`). -/
theorem pi_count_ident_proof {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hOK : BarePathOK P w) :
    (permBare P w).card ≤
      2 + (missBare P w).card + (1 + (d + 1) + (d + 1) * (d + 1)) * (laterEndsBare P w).card := by
  have hsub : permBare P w ⊆
      ({0, t} ∪ missBare P w) ∪
        (laterEndsBare P w ∪ (laterEndsBare P w).biUnion (partnersBare P w)) := by
    intro i hi
    unfold permBare PermOf at hi
    simp only [mem_union, mem_filter, mem_range, Finset.Nonempty] at hi
    rcases hi with hi | ⟨hit, j, hjt, hij⟩
    · exact mem_union_left _ (mem_union.mpr hi)
    · apply mem_union_right
      rcases Nat.lt_or_ge i j with hlt | hge
      · apply mem_union_right
        rw [mem_biUnion]
        refine ⟨j, ?_, ?_⟩
        · simp only [laterEndsBare, mem_filter, mem_range]
          exact ⟨hjt, i, hlt, hij⟩
        · simp only [partnersBare, mem_filter, mem_range]
          exact ⟨hit, hij⟩
      · apply mem_union_left
        simp only [laterEndsBare, mem_filter, mem_range]
        have hne : i ≠ j := hij.1
        exact ⟨hit, j, by omega, identP_symm P.GS (bareVtx P w) hij⟩
  refine le_trans (card_le_card hsub) ?_
  refine le_trans (card_union_le _ _) ?_
  have h0 : ({0, t} : Finset ℕ).card ≤ 2 := le_trans (card_insert_le _ _) (by simp)
  have h1 : ({0, t} ∪ missBare P w).card ≤ 2 + (missBare P w).card :=
    le_trans (card_union_le _ _) (by omega)
  have h2 : (laterEndsBare P w ∪ (laterEndsBare P w).biUnion (partnersBare P w)).card ≤
      (laterEndsBare P w).card + (laterEndsBare P w).card * ((d + 1) + (d + 1) * (d + 1)) := by
    refine le_trans (card_union_le _ _) ?_
    have := card_biUnion_le (s := laterEndsBare P w) (t := partnersBare P w)
    have h3 : ∑ j ∈ laterEndsBare P w, (partnersBare P w j).card ≤
        (laterEndsBare P w).card * ((d + 1) + (d + 1) * (d + 1)) := by
      refine le_trans (Finset.sum_le_sum fun j _ => card_partnersBare_le P w hOK j) ?_
      rw [Finset.sum_const, smul_eq_mul]
    omega
  calc _ ≤ (2 + (missBare P w).card) +
        ((laterEndsBare P w).card + (laterEndsBare P w).card * ((d + 1) + (d + 1) * (d + 1))) :=
        add_le_add h1 h2
    _ = _ := by ring

end CritFPTAS.SCB25

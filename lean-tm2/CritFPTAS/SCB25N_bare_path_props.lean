import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `bare_path_props` (`proof/words.md:15`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset

private lemma bareVtx_tail {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d (t + 1)) {s : ℕ} (hs : s ≤ t) :
    bareVtx P w s = bareVtx P (Fin.tail w) s := by
  have hp : wordPref w s (by omega) = wordPref (Fin.tail w) s hs := by
    funext i
    simp only [wordPref, Fin.tail]
    congr 1
    ext
    dsimp
    omega
  unfold bareVtx
  rw [dif_pos (by omega), dif_pos hs, hp]

private lemma bareRun_path_inv {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
      (∀ s ≤ t, bareVtx P w s ∈ bs.visited) ∧
      (∀ s < t, P.GS.Adj (bareVtx P w s) (bareVtx P w (s + 1))) ∧
      (∀ i j, i ≤ t → j ≤ t → bareVtx P w i = bareVtx P w j → i = j) := by
  intro t
  induction t with
  | zero =>
    intro w bs hbs
    have h0 : P.bareRun w = some ⟨{P.root}, P.root, none⟩ := rfl
    rw [h0, Option.some.injEq] at hbs
    subst bs
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      have hs0 : s = 0 := by omega
      subst s
      simp only [bareVtx_zero, mem_singleton]
    · intro s hs
      omega
    · intro i j hi hj _
      omega
  | succ t ih =>
    intro w bs hbs
    have hbind : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := hbs
    obtain ⟨bs0, hbs0, hstep⟩ := Option.bind_eq_some_iff.mp hbind
    obtain ⟨u, hu, huS, hnv, rfl⟩ := P.bdc_step hstep
    obtain ⟨hvis0, hadj0, hinj0⟩ := ih (Fin.tail w) bs0 hbs0
    have hlast : bareVtx P w (t + 1) = u := by
      unfold bareVtx
      rw [dif_pos le_rfl, wordPref_self, hbs]
    have hcur : bareVtx P w t = bs0.cur := by
      rw [bareVtx_tail P w le_rfl]
      have hself : bareVtx P (Fin.tail w) t = bs0.cur := by
        unfold bareVtx
        rw [dif_pos le_rfl, wordPref_self, hbs0]
      exact hself
    have hbsS : bs0.visited ⊆ P.S := (P.bdc_inv (Fin.tail w) bs0 hbs0).2
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      by_cases hst : s ≤ t
      · rw [bareVtx_tail P w hst]
        exact mem_insert_of_mem (hvis0 s hst)
      · have hse : s = t + 1 := by omega
        subst s
        rw [hlast]
        exact mem_insert_self u bs0.visited
    · intro s hs
      by_cases hst : s < t
      · rw [bareVtx_tail P w (by omega), bareVtx_tail P w (by omega)]
        exact hadj0 s hst
      · have hse : s = t := by omega
        subst s
        rw [hcur, hlast]
        exact ⟨(P.slot_adj _ _ _ _ hu).1,
          hbsS ((P.bdc_inv (Fin.tail w) bs0 hbs0).1), huS⟩
    · intro i j hi hj heq
      by_cases hi' : i ≤ t <;> by_cases hj' : j ≤ t
      · rw [bareVtx_tail P w hi', bareVtx_tail P w hj'] at heq
        exact hinj0 i j hi' hj' heq
      · have hje : j = t + 1 := by omega
        subst j
        rw [bareVtx_tail P w hi', hlast] at heq
        exact absurd (heq ▸ hvis0 i hi') hnv
      · have hie : i = t + 1 := by omega
        subst i
        rw [hlast, bareVtx_tail P w hj'] at heq
        exact absurd (heq.symm ▸ hvis0 j hj') hnv
      · omega

private lemma slot_miss_iff_degree {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (v p : V) (hvS : v ∈ P.S) (hvp : P.GS.Adj v p) :
    (∃ j : Fin d, match P.slots v (some p) j with
      | none => True
      | some u => u ∉ P.S) ↔ P.GS.degree v ≠ d + 1 := by
  classical
  let A : Finset (Fin d) := univ.filter fun j => ∃ u ∈ P.S, P.slots v (some p) j = some u
  have hpN : p ∈ P.GS.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).2 hvp
  have hcard : A.card = ((P.GS.neighborFinset v).erase p).card := by
    refine Finset.card_bij (fun j _ => (P.slots v (some p) j).getD v) ?_ ?_ ?_
    · intro j hj
      obtain ⟨u, huS, hu⟩ := (mem_filter.1 hj).2
      rw [hu]
      simp only [Option.getD_some]
      refine mem_erase.2 ⟨?_, (SimpleGraph.mem_neighborFinset _ _ _).2
        ⟨(P.slot_adj _ _ _ _ hu).1, hvS, huS⟩⟩
      intro hup
      exact (P.slot_adj _ _ _ _ hu).2 (by rw [hup])
    · intro j₁ hj₁ j₂ hj₂ heq
      obtain ⟨u₁, -, hu₁⟩ := (mem_filter.1 hj₁).2
      obtain ⟨u₂, -, hu₂⟩ := (mem_filter.1 hj₂).2
      rw [hu₁, hu₂] at heq
      simp only [Option.getD_some] at heq
      subst u₂
      exact P.slot_inj _ _ _ _ _ hu₁ hu₂
    · intro u hu
      obtain ⟨hup, huN⟩ := mem_erase.1 hu
      have huGS := (SimpleGraph.mem_neighborFinset _ _ _).1 huN
      obtain ⟨j, hj⟩ := P.slot_cover v (some p) u huGS.2.2 huGS.1
        (fun h => hup (Option.some.inj h).symm) (fun h => by cases h)
        (fun x hx => by cases Option.some.inj hx; exact hvp.1)
      have hjA : j ∈ A := mem_filter.2 ⟨mem_univ _, ⟨u, huGS.2.2, hj⟩⟩
      refine ⟨j, hjA, ?_⟩
      rw [hj]
      rfl
  have hbad : (∃ j : Fin d, match P.slots v (some p) j with
      | none => True
      | some u => u ∉ P.S) ↔ A ≠ univ := by
    constructor
    · rintro ⟨j, hj⟩ hA
      have hjA : j ∈ A := by rw [hA]; exact mem_univ _
      obtain ⟨u, huS, hu⟩ := (mem_filter.1 hjA).2
      rw [hu] at hj
      exact hj huS
    · intro hA
      by_contra hn
      apply hA
      rw [eq_univ_iff_forall]
      intro j
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      cases hs : P.slots v (some p) j with
      | none => exact False.elim (hn ⟨j, by rw [hs]; trivial⟩)
      | some u =>
        by_cases huS : u ∈ P.S
        · exact ⟨u, huS, rfl⟩
        · exact False.elim (hn ⟨j, by rw [hs]; exact huS⟩)
  rw [hbad]
  have hAc : A.card = d ↔ P.GS.degree v = d + 1 := by
    rw [hcard]
    have he := Finset.card_erase_add_one hpN
    rw [SimpleGraph.card_neighborFinset_eq_degree] at he
    omega
  have hAu : A = univ ↔ A.card = d := by
    constructor
    · intro h; rw [h]; simp
    · intro h
      exact Finset.eq_univ_of_card A (by simpa using h)
  exact not_congr (hAu.trans hAc)

/-- Proof of node `bare_path_props` (`proof/words.md:15`). -/
theorem bare_path_props_proof {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true) :
    BarePathOK P w := by
  classical
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hw
  obtain ⟨hvis, hadj, hinj⟩ := bareRun_path_inv P w bs hbs
  have hvS : ∀ s, s ≤ t → bareVtx P w s ∈ P.S :=
    fun s hs => (P.bdc_inv w bs hbs).2 (hvis s hs)
  refine ⟨hvS, hadj, hinj, ?_⟩
  intro i hi1 hit
  have hvp : P.GS.Adj (bareVtx P w i) (bareVtx P w (i - 1)) := by
    have h := (hadj (i - 1) (by omega)).symm
    simpa [Nat.sub_add_cancel hi1] using h
  simp only [missBare, mem_filter, mem_Icc, hi1, show i ≤ t - 1 by omega, true_and]
  exact slot_miss_iff_degree P _ _ (hvS i (by omega)) hvp

end CritFPTAS.SCB25

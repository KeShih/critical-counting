import CritFPTAS.KIDDefs

/-!
# Node proof `bare_path_simple` (`KIDN_bare_path_simple`)

Proves `KIDNodes.bare_path_simple` verbatim (`ScaleLocal.lean:1159`, `words.md:15`).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset

private lemma bareVtx_le_tail {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d (t + 1)) {i : ℕ} (hi : i ≤ t) :
    bareVtx P w i = bareVtx P (Fin.tail w) i := by
  by_cases hlt : i < t
  · have hlt' : i < t + 1 := by omega
    unfold bareVtx
    rw [dif_pos hlt', dif_pos hlt]
    exact AH.pivAt_castSucc P w ⟨i, hlt⟩
  · have heq : i = t := by omega
    rw [heq]
    unfold bareVtx
    rw [dif_pos (Nat.lt_succ_self t), dif_neg (Nat.lt_irrefl t), if_pos rfl]
    unfold AH.pivAt
    have hl : AH.bareAt P w ⟨t, Nat.lt_succ_self t⟩ = P.bareRun (Fin.tail w) :=
      AH.bareAt_last P w
    rw [hl]
    cases P.bareRun (Fin.tail w) <;> rfl

private lemma bareRun_visited_simple {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
      (∀ i ≤ t, bareVtx P w i ∈ bs.visited) ∧ BarePathSimple P w := by
  intro t
  induction t with
  | zero =>
    intro w bs hbs
    have h0 : P.bareRun w = some ⟨{P.root}, P.root, none⟩ := rfl
    rw [h0, Option.some.injEq] at hbs
    subst hbs
    refine ⟨?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst this
      simp [bareVtx, h0]
    · intro i j hi hj _
      omega
  | succ t ih =>
    intro w bs hbs
    have hbind : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := hbs
    obtain ⟨bs0, hbs0, hstep⟩ := Option.bind_eq_some_iff.mp hbind
    unfold DirectedProblem.bareStep at hstep
    cases hslot : P.slots bs0.cur bs0.pred ((w 0).1 (w 0).2) with
    | none => rw [hslot] at hstep; cases hstep
    | some u =>
      rw [hslot] at hstep
      dsimp only at hstep
      split_ifs at hstep with hu
      cases hstep
      obtain ⟨hvis0, hsimp0⟩ := ih (Fin.tail w) bs0 hbs0
      have hlast : bareVtx P w (t + 1) = u := by
        unfold bareVtx
        rw [dif_neg (Nat.lt_irrefl _), if_pos rfl, hbs]
        rfl
      refine ⟨?_, ?_⟩
      · intro i hi
        by_cases hle : i ≤ t
        · rw [bareVtx_le_tail P w hle]
          exact Finset.mem_insert_of_mem (hvis0 i hle)
        · have : i = t + 1 := by omega
          subst this
          rw [hlast]
          exact Finset.mem_insert_self u bs0.visited
      · intro i j hi hj heq
        by_cases hi' : i ≤ t <;> by_cases hj' : j ≤ t
        · rw [bareVtx_le_tail P w hi', bareVtx_le_tail P w hj'] at heq
          exact hsimp0 i j hi' hj' heq
        · have hje : j = t + 1 := by omega
          subst hje
          rw [bareVtx_le_tail P w hi', hlast] at heq
          exact absurd (heq ▸ hvis0 i hi') hu.2
        · have hie : i = t + 1 := by omega
          subst hie
          rw [hlast, bareVtx_le_tail P w hj'] at heq
          exact absurd (heq.symm ▸ hvis0 j hj') hu.2
        · omega

/-- Live words are bare-simple and `bareVtx` is injective on `[0, t]` (`ScaleLocal.lean:1159`, `words.md:15`). -/
theorem bare_path_simple_proof {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) :
    (P.live w → (P.bareRun w).isSome) ∧ ((P.bareRun w).isSome → BarePathSimple P w) := by
  refine ⟨?_, ?_⟩
  · intro hlive
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hlive
    obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
    simp [hbs]
  · intro hbare
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hbare
    exact (bareRun_visited_simple P w bs hbs).2

end CritFPTAS.SC.KID

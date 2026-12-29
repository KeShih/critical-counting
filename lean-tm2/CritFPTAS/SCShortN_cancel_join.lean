import CritFPTAS.SCShortDefs

/-!
# Proof of `cancel_join` (`SCShortN_cancel_join`, sorry-free)

Source: `proof/geometry.md:14`, `proof/shortening.md:7, 32`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open CritFPTAS.SC.Phi.Filter (IsWalk walk_concat)

private lemma nodup_getElem?_ne {α : Type*} {L : List α} (hnd : L.Nodup) {i j : ℕ}
    (hij : i ≠ j) (hi : i < L.length) (hj : j < L.length) : L[i]? ≠ L[j]? := by
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  intro heq
  have hval : L[i] = L[j] := Option.some.inj heq
  exact hij ((List.Nodup.getElem_inj_iff hnd).mp hval)

private lemma isChain_prefix_of_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : List.IsChain R (l₁ ++ l₂)) : List.IsChain R l₁ :=
  (List.isChain_append.mp h).1

private lemma cancelJoinAux_spec {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (ar κ : List V) (u w z : V),
      ar ≠ [] → List.IsChain G.Adj ar.reverse → ar.Nodup →
      ar.head? = some w → ar.getLast? = some u →
      IsWalk G κ → κ.Nodup → κ.head? = some w → κ.getLast? = some z →
      let res := cancelJoinAux ar κ
      res.1 ≤ ar.length - 1 ∧
      res.1 ≤ κ.length - 1 ∧
      res.2.length + 2 * res.1 = ar.length + κ.length - 1 ∧
      IsWalk G res.2 ∧
      res.2.head? = some u ∧
      res.2.getLast? = some z ∧
      (∀ k, k + res.1 < ar.length → res.2[k]? = ar.reverse[k]?) ∧
      (∀ x ∈ res.2, x ∈ ar ∨ x ∈ κ) ∧
      (∀ k, k + 2 < res.2.length → res.2[k]? ≠ res.2[k + 2]?) := by
  intro ar
  induction ar with
  | nil => intro κ u w z hne; exact absurd rfl hne
  | cons x ar' ih =>
    intro κ u w z _ hch_ar hnd_ar hhd_ar hlt_ar hwk_k hnd_k hhd_k hlt_k
    have hxw : x = w := Option.some.inj (by simpa using hhd_ar)
    subst hxw
    cases ar' with
    | nil =>
      have hxu : x = u := Option.some.inj (by simpa using hlt_ar)
      subst hxu
      cases κ with
      | nil => exact absurd rfl hwk_k.1
      | cons y kr =>
        have hyx : y = x := Option.some.inj (by simpa using hhd_k)
        subst hyx
        simp only [cancelJoinAux, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.length_cons, List.length_nil]
        refine ⟨by omega, by omega, by omega, hwk_k, hhd_k, hlt_k, ?_, ?_, ?_⟩
        · intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          simp
        · intro a ha; exact Or.inr ha
        · intro k hk
          have hklt : k + 2 < (y :: kr).length := by simp at hk ⊢; omega
          exact nodup_getElem?_ne hnd_k (by omega) (by omega) hklt
    | cons x' ar'' =>
      cases κ with
      | nil => exact absurd rfl hwk_k.1
      | cons y kr =>
        have hyx : y = x := Option.some.inj (by simpa using hhd_k)
        subst hyx
        cases kr with
        | nil =>
          have hyz : y = z := Option.some.inj (by simpa using hlt_k)
          subst hyz
          simp only [cancelJoinAux, List.append_nil, List.length_cons, List.length_nil]
          have hrev_ne : (y :: x' :: ar'').reverse ≠ [] := by simp
          have hrev_hd : (y :: x' :: ar'').reverse.head? = some u := by
            rw [List.head?_reverse]; exact hlt_ar
          have hrev_lt : (y :: x' :: ar'').reverse.getLast? = some y := by
            rw [List.getLast?_reverse]; simp
          have hrev_nd : (y :: x' :: ar'').reverse.Nodup := List.nodup_reverse.mpr hnd_ar
          refine ⟨by omega, by omega, ?_, ⟨hrev_ne, hch_ar⟩, hrev_hd, hrev_lt, ?_, ?_, ?_⟩
          · simp
          · intro k _; trivial
          · intro a ha; left; exact List.mem_reverse.mp ha
          · intro k hk
            exact nodup_getElem?_ne hrev_nd (by omega) (by omega) hk
        | cons y' kr' =>
          by_cases hxy' : x' = y'
          · subst hxy'
            simp only [cancelJoinAux, true_and, if_true]
            have hrev_split : (y :: x' :: ar'').reverse = (x' :: ar'').reverse ++ [y] := by
              simp [List.reverse_cons]
            have hch1 : List.IsChain G.Adj (x' :: ar'').reverse := by
              rw [hrev_split] at hch_ar
              exact isChain_prefix_of_append hch_ar
            have hnd1 : (x' :: ar'').Nodup := (List.nodup_cons.mp hnd_ar).2
            have hlt1 : (x' :: ar'').getLast? = some u := by
              simpa [List.getLast?_cons_cons] using hlt_ar
            have hwk1 : IsWalk G (x' :: kr') :=
              ⟨List.cons_ne_nil _ _, (List.isChain_cons.mp hwk_k.2).2⟩
            have hnd_k1 : (x' :: kr').Nodup := (List.nodup_cons.mp hnd_k).2
            have hlt_k1 : (x' :: kr').getLast? = some z := by
              simpa [List.getLast?_cons_cons] using hlt_k
            have hrec := ih (x' :: kr') u x' z (List.cons_ne_nil _ _) hch1 hnd1 rfl hlt1
              hwk1 hnd_k1 rfl hlt_k1
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hrec
            refine ⟨by simp at h1 ⊢; omega, by simp at h2 ⊢; omega,
              by simp at h3 ⊢; omega, h4, h5, h6, ?_, ?_, h9⟩
            · intro k hk
              have hk' : k + (cancelJoinAux (x' :: ar'') (x' :: kr')).1 < (x' :: ar'').length := by
                simp at hk ⊢; omega
              have h7k := h7 k hk'
              rw [h7k, hrev_split, List.getElem?_append_left (by rw [List.length_reverse]; omega)]
            · intro a ha
              rcases h8 a ha with ha1 | ha2
              · exact Or.inl (List.mem_cons_of_mem y ha1)
              · exact Or.inr (List.mem_cons_of_mem y ha2)
          · simp only [cancelJoinAux, hxy', and_false, if_false]
            set A := (y :: x' :: ar'').reverse
            set κ' := y :: y' :: kr'
            have hA_ne : A ≠ [] := by simp [A]
            have hA_wk : IsWalk G A := ⟨hA_ne, hch_ar⟩
            have hA_hd : A.head? = some u := by
              rw [List.head?_reverse]; exact hlt_ar
            have hA_lt : A.getLast? = some y := by
              rw [List.getLast?_reverse]; simp
            have hcat := walk_concat hA_wk hwk_k (by rw [hA_lt]; exact hhd_k)
            change IsWalk G (A ++ (y' :: kr')) ∧ (A ++ (y' :: kr')).head? = A.head? ∧
              (A ++ (y' :: kr')).getLast? = (y :: y' :: kr').getLast? ∧
              (A ++ (y' :: kr')).length + 1 = A.length + (y :: y' :: kr').length at hcat
            have hA_len : A.length = ar''.length + 2 := by simp [A]
            have hA_nd : A.Nodup := List.nodup_reverse.mpr hnd_ar
            refine ⟨by omega, by omega, ?_, hcat.1, ?_, ?_, ?_, ?_, ?_⟩
            · have hlen := hcat.2.2.2
              simp [A, κ'] at hlen ⊢; omega
            · rw [hcat.2.1]; exact hA_hd
            · rw [hcat.2.2.1]; exact hlt_k
            · intro k hk
              rw [List.getElem?_append_left (by simp [A] at hk ⊢; omega)]
            · intro a ha
              rcases List.mem_append.mp ha with ha1 | ha2
              · exact Or.inl (List.mem_reverse.mp ha1)
              · exact Or.inr (List.mem_cons_of_mem y ha2)
            · intro k hk
              have hlenW : (A ++ (y' :: kr')).length = A.length + (y' :: kr').length :=
                List.length_append
              by_cases h1 : k + 2 < A.length
              · rw [List.getElem?_append_left (by omega), List.getElem?_append_left h1]
                exact nodup_getElem?_ne hA_nd (by omega) (by omega) h1
              · by_cases h2 : k + 2 = A.length
                · have hAsplit : A = ar''.reverse ++ [x', y] := by
                    simp [A, List.reverse_cons, List.append_assoc]
                  have hk_eq : k = ar''.reverse.length := by
                    have : A.length = ar''.reverse.length + 2 := by simp [A]
                    omega
                  have hleft : (A ++ (y' :: kr'))[k]? = some x' := by
                    rw [List.getElem?_append_left (by omega), hAsplit, hk_eq,
                      List.getElem?_append_right le_rfl]
                    simp
                  have hright : (A ++ (y' :: kr'))[k + 2]? = some y' := by
                    rw [h2, List.getElem?_append_right le_rfl]
                    simp
                  rw [hleft, hright]
                  intro heq
                  exact hxy' (Option.some.inj heq)
                · by_cases h3 : k + 1 = A.length
                  · have hAsplit : A = (x' :: ar'').reverse ++ [y] := by
                      simp [A, List.reverse_cons]
                    have hk_eq : k = (x' :: ar'').reverse.length := by
                      have : A.length = (x' :: ar'').reverse.length + 1 := by simp [A]
                      omega
                    have hleft : (A ++ (y' :: kr'))[k]? = κ'[0]? := by
                      rw [List.getElem?_append_left (by omega), hAsplit, hk_eq,
                        List.getElem?_append_right le_rfl]
                      simp [κ']
                    have hright : (A ++ (y' :: kr'))[k + 2]? = κ'[2]? := by
                      rw [List.getElem?_append_right (by omega)]
                      have hsub : k + 2 - A.length = 1 := by omega
                      rw [hsub]
                      simp [κ']
                    rw [hleft, hright]
                    exact nodup_getElem?_ne hnd_k (by omega) (by simp [κ'])
                      (by rw [hlenW] at hk; simp [κ'] at hk ⊢; omega)
                  · have hk_ge : A.length ≤ k := by omega
                    rw [List.getElem?_append_right hk_ge,
                      List.getElem?_append_right (by omega)]
                    have heq1 : (y' :: kr')[k - A.length]? = κ'[k - A.length + 1]? := rfl
                    have heq2 : (y' :: kr')[k + 2 - A.length]? = κ'[k - A.length + 3]? := by
                      have : k + 2 - A.length = (k - A.length) + 2 := by omega
                      rw [this]; rfl
                    rw [heq1, heq2]
                    exact nodup_getElem?_ne hnd_k (by omega)
                      (by rw [hlenW] at hk; simp [κ'] at hk ⊢; omega)
                      (by rw [hlenW] at hk; simp [κ'] at hk ⊢; omega)

/-- Proof of node `cancel_join` (`proof/geometry.md:14`). -/
theorem cancel_join_proof : CancelJoinStmt := by
  intro V _ G A κ u w z hwkA hndA hhdA hltA hwkK hndK hhdK hltK
  have hrev_ne : A.reverse ≠ [] := by simp [hwkA.1]
  have hrev_rev : A.reverse.reverse = A := List.reverse_reverse A
  have hrev_nd : A.reverse.Nodup := List.nodup_reverse.mpr hndA
  have hrev_hd : A.reverse.head? = some w := by rw [List.head?_reverse]; exact hltA
  have hrev_lt : A.reverse.getLast? = some u := by rw [List.getLast?_reverse]; exact hhdA
  have h := cancelJoinAux_spec G A.reverse κ u w z hrev_ne (by rw [hrev_rev]; exact hwkA.2)
    hrev_nd hrev_hd hrev_lt hwkK hndK hhdK hltK
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [cancelJoin]
  rw [List.length_reverse] at h1 h3 h7
  rw [hrev_rev] at h7
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9⟩
  intro x hx
  rcases h8 x hx with hx1 | hx2
  · exact Or.inl (List.mem_reverse.mp hx1)
  · exact Or.inr hx2

end CritFPTAS.SCShort

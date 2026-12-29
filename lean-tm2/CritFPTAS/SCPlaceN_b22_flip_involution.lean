import CritFPTAS.SCPlaceDefs

/-!
# Node proof `b22_flip_involution` (`SCPlaceN_b22_flip_involution`)

Proves `SCPlace.N.b22_flip_involution` verbatim (`placement.md:61`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset

private lemma mem_b22Choices_iff (n : ℕ) (α : Option (ℕ × Bool)) :
    α ∈ b22Choices n ↔ α = none ∨ ∃ h b, 1 ≤ h ∧ h ≤ n ∧ α = some (h, b) := by
  unfold b22Choices
  simp only [mem_insert, mem_biUnion, mem_Icc, mem_singleton]
  constructor
  · rintro (rfl | ⟨h, ⟨h1, hn⟩, rfl | rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h, true, h1, hn, rfl⟩
    · exact Or.inr ⟨h, false, h1, hn, rfl⟩
  · rintro (rfl | ⟨h, b, h1, hn, rfl⟩)
    · exact Or.inl rfl
    · right
      refine ⟨h, ⟨h1, hn⟩, ?_⟩
      cases b <;> simp

private lemma flipChoice_invol (α : Option (ℕ × Bool)) : flipChoice (flipChoice α) = α := by
  cases α with
  | none => rfl
  | some p => cases p with | mk h b => cases b <;> rfl

private lemma noniso_flip_props (pos n : ℕ) (M : Finset ℕ) (α : Option (ℕ × Bool))
    (hmem : α ∈ b22Choices n) (hdis : Disjoint M (forbWinAlt pos α))
    (hnoniso : ¬ isIsoChoice pos n M α) :
    flipChoice α ∈ b22Choices n ∧
    Disjoint M (forbWinAlt pos (flipChoice α)) ∧
    ¬ isIsoChoice pos n M (flipChoice α) ∧
    flipChoice α ≠ α ∧
    ∀ {R : Type*} [CommRing R] (Kf : ℕ → R) (Kinf : R),
      choiceW Kf Kinf (flipChoice α) = -choiceW Kf Kinf α := by
  rcases (mem_b22Choices_iff n α).mp hmem with rfl | ⟨h, b, h1, hn, rfl⟩
  · exact absurd (Or.inl rfl) hnoniso
  have hlt : h < firstGap pos n M := by
    cases b with
    | true =>
      have he1 : forbWinAlt pos (some (h, true)) = Icc (pos + 1) (pos + (h - 1)) := by
        unfold forbWinAlt; dsimp only; congr 1; omega
      rw [he1, disjoint_forb_iff_lt_firstGap pos n M (by omega)] at hdis
      by_contra hge
      have heq : firstGap pos n M = h := by omega
      apply hnoniso
      exact Or.inr ⟨by omega, by rw [heq]⟩
    | false =>
      have he2 : forbWinAlt pos (some (h, false)) = Icc (pos + 1) (pos + h) := rfl
      rwa [he2, disjoint_forb_iff_lt_firstGap pos n M hn] at hdis
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (mem_b22Choices_iff n _).mpr (Or.inr ⟨h, !b, h1, hn, rfl⟩)
  · cases b with
    | true =>
      change Disjoint M (Icc (pos + 1) (pos + h))
      exact (disjoint_forb_iff_lt_firstGap pos n M hn).mpr hlt
    | false =>
      have he1 : forbWinAlt pos (some (h, true)) = Icc (pos + 1) (pos + (h - 1)) := by
        unfold forbWinAlt; dsimp only; congr 1; omega
      change Disjoint M (forbWinAlt pos (some (h, true)))
      rw [he1, disjoint_forb_iff_lt_firstGap pos n M (by omega)]
      omega
  · unfold flipChoice isIsoChoice
    push Not
    refine ⟨by simp, fun _ heq => ?_⟩
    have hhg : h = firstGap pos n M := by
      have := Option.some.inj heq
      exact congrArg Prod.fst this
    omega
  · cases b <;> simp [flipChoice]
  · intro R _ Kf Kinf
    cases b <;> simp [flipChoice, choiceW]

/-- Explicit `(B22)` sign-flipping involution on `univ \ isoAlt` over any `CommRing` (`placement.md:61`). -/
theorem b22_flip_involution_proof {Opt R : Type*} [Fintype Opt] [DecidableEq Opt] [CommRing R]
    (opt : Opt → BaseItem R) :
    (∀ x ∈ Finset.univ \ isoAlt opt, b22Flip opt x ∈ Finset.univ \ isoAlt opt) ∧
    (∀ x ∈ Finset.univ \ isoAlt opt, b22Flip opt (b22Flip opt x) = x) ∧
    (∀ x ∈ Finset.univ \ isoAlt opt, b22Flip opt x ≠ x) ∧
    (∀ x ∈ Finset.univ \ isoAlt opt, altItemW opt (b22Flip opt x) = -altItemW opt x) := by
  have hcore : ∀ x ∈ Finset.univ \ isoAlt opt,
      b22Flip opt x ∈ Finset.univ \ isoAlt opt ∧
      b22Flip opt (b22Flip opt x) = x ∧
      b22Flip opt x ≠ x ∧
      altItemW opt (b22Flip opt x) = -altItemW opt x := by
    intro x hx
    set b := opt x.1.1
    set σ := x.1.2
    have hnotiso : ¬ b.AllIso σ := by
      simpa [isoAlt] using (mem_sdiff.mp hx).2
    set bad := Finset.univ.filter fun ℓ : Fin b.nLab =>
      ¬ isIsoChoice (b.labPos ℓ) (b.labHor ℓ) b.marks (σ ℓ)
    have hbad_ne : bad.Nonempty := by
      unfold BaseItem.AllIso at hnotiso
      push Not at hnotiso
      obtain ⟨ℓ, hℓ⟩ := hnotiso
      exact ⟨ℓ, mem_filter.mpr ⟨mem_univ ℓ, hℓ⟩⟩
    set ℓ₀ := bad.min' hbad_ne
    have hℓ₀_noniso : ¬ isIsoChoice (b.labPos ℓ₀) (b.labHor ℓ₀) b.marks (σ ℓ₀) :=
      (mem_filter.mp (Finset.min'_mem bad hbad_ne)).2
    have hdis_ℓ₀ : Disjoint b.marks (forbWinAlt (b.labPos ℓ₀) (σ ℓ₀)) :=
      Disjoint.mono_right
        (Finset.subset_biUnion_of_mem (fun ℓ => forbWinAlt (b.labPos ℓ) (σ ℓ)) (mem_univ ℓ₀))
        x.2.2
    have hfp := noniso_flip_props (b.labPos ℓ₀) (b.labHor ℓ₀) b.marks (σ ℓ₀)
      (x.2.1 ℓ₀) hdis_ℓ₀ hℓ₀_noniso
    set σ' := Function.update σ ℓ₀ (flipChoice (σ ℓ₀))
    have hok' : b.InternOK σ' := by
      refine ⟨fun ℓ => ?_, ?_⟩
      · by_cases hℓ : ℓ = ℓ₀
        · subst hℓ; simpa [σ'] using hfp.1
        · simpa [σ', Function.update_of_ne hℓ] using x.2.1 ℓ
      · unfold BaseItem.forb
        rw [Finset.disjoint_biUnion_right]
        intro ℓ _
        by_cases hℓ : ℓ = ℓ₀
        · subst hℓ; simpa [σ'] using hfp.2.1
        · simp only [σ', Function.update_of_ne hℓ]
          exact Disjoint.mono_right
            (Finset.subset_biUnion_of_mem (fun j => forbWinAlt (b.labPos j) (σ j)) (mem_univ ℓ))
            x.2.2
    have hflip_eq : b22Flip opt x = ⟨⟨x.1.1, σ'⟩, hok'⟩ := by
      unfold b22Flip
      dsimp only
      rw [dif_pos hbad_ne, dif_pos hok']
    have hbad_eq : (Finset.univ.filter fun ℓ : Fin b.nLab =>
        ¬ isIsoChoice (b.labPos ℓ) (b.labHor ℓ) b.marks (σ' ℓ)) = bad := by
      ext ℓ
      simp only [bad, mem_filter, mem_univ, true_and]
      by_cases hℓ : ℓ = ℓ₀
      · subst hℓ
        simp only [σ', Function.update_self]
        exact ⟨fun _ => hℓ₀_noniso, fun _ => hfp.2.2.1⟩
      · simp [σ', Function.update_of_ne hℓ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hflip_eq, mem_sdiff]
      refine ⟨mem_univ _, ?_⟩
      simp only [isoAlt, mem_filter, mem_univ, true_and]
      intro hall
      exact hfp.2.2.1 (by simpa [σ'] using hall ℓ₀)
    · rw [hflip_eq]
      unfold b22Flip
      dsimp only
      have hbad'_ne : (Finset.univ.filter fun ℓ : Fin b.nLab =>
          ¬ isIsoChoice (b.labPos ℓ) (b.labHor ℓ) b.marks (σ' ℓ)).Nonempty := by
        rwa [hbad_eq]
      rw [dif_pos hbad'_ne]
      have hmin_eq : (Finset.univ.filter fun ℓ : Fin b.nLab =>
          ¬ isIsoChoice (b.labPos ℓ) (b.labHor ℓ) b.marks (σ' ℓ)).min' hbad'_ne = ℓ₀ := by
        simp only [hbad_eq]; rfl
      have hupd : Function.update σ'
          ((Finset.univ.filter fun ℓ : Fin b.nLab =>
            ¬ isIsoChoice (b.labPos ℓ) (b.labHor ℓ) b.marks (σ' ℓ)).min' hbad'_ne)
          (flipChoice (σ' ((Finset.univ.filter fun ℓ : Fin b.nLab =>
            ¬ isIsoChoice (b.labPos ℓ) (b.labHor ℓ) b.marks (σ' ℓ)).min' hbad'_ne))) = σ := by
        rw [hmin_eq]
        ext ℓ
        by_cases hℓ : ℓ = ℓ₀
        · subst hℓ; simp [σ', flipChoice_invol]
        · simp [σ', Function.update_of_ne hℓ]
      have hok_back : b.InternOK (Function.update σ'
          ((Finset.univ.filter fun ℓ : Fin b.nLab =>
            ¬ isIsoChoice (b.labPos ℓ) (b.labHor ℓ) b.marks (σ' ℓ)).min' hbad'_ne)
          (flipChoice (σ' ((Finset.univ.filter fun ℓ : Fin b.nLab =>
            ¬ isIsoChoice (b.labPos ℓ) (b.labHor ℓ) b.marks (σ' ℓ)).min' hbad'_ne)))) := by
        rw [hupd]; exact x.2
      rw [dif_pos hok_back]
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq hupd))
    · rw [hflip_eq]
      intro heq
      have hσeq : σ' = σ := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val heq)).2
      have h0 : σ' ℓ₀ = σ ℓ₀ := congrFun hσeq ℓ₀
      simp only [σ', Function.update_self] at h0
      exact hfp.2.2.2.1 h0
    · rw [hflip_eq]
      unfold altItemW BaseItem.altW
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ ℓ₀),
          ← Finset.mul_prod_erase Finset.univ _ (mem_univ ℓ₀)]
      have hrest : ∏ ℓ ∈ Finset.univ.erase ℓ₀, choiceW (b.labKf ℓ) (b.labKinf ℓ) (σ' ℓ) =
          ∏ ℓ ∈ Finset.univ.erase ℓ₀, choiceW (b.labKf ℓ) (b.labKinf ℓ) (σ ℓ) := by
        refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        have hne : ℓ ≠ ℓ₀ := (mem_erase.mp hℓ).1
        simp [σ', Function.update_of_ne hne]
      rw [hrest]
      simp only [σ', Function.update_self]
      rw [hfp.2.2.2.2]
      ring
  exact ⟨fun x hx => (hcore x hx).1, fun x hx => (hcore x hx).2.1,
    fun x hx => (hcore x hx).2.2.1, fun x hx => (hcore x hx).2.2.2⟩

end CritFPTAS.SCPlace.N

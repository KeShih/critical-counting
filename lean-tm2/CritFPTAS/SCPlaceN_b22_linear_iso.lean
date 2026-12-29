import CritFPTAS.SCPlaceDefs

/-!
# Node proof `b22_linear_iso` (`SCPlaceN_b22_linear_iso`)

Proves `SCPlace.N.b22_linear_iso` verbatim (`placement.md:61`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset

private lemma single_iso_sum {R : Type*} [CommRing R] (pos n : ℕ) (M : Finset ℕ)
    (Kf : ℕ → R) (Kinf : R) :
    (∑ α ∈ (b22Choices n).filter (fun α => isIsoChoice pos n M α), choiceW Kf Kinf α) =
      kAtFirstMark pos n M Kf Kinf := by
  set g := firstGap pos n M
  have hg1 : 1 ≤ g := one_le_firstGap pos n M
  unfold kAtFirstMark
  by_cases hgn : g ≤ n
  · rw [if_pos hgn]
    have hset : (b22Choices n).filter (fun α => isIsoChoice pos n M α) =
        ({none, some (g, true)} : Finset (Option (ℕ × Bool))) := by
      ext α
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      unfold isIsoChoice
      constructor
      · rintro ⟨_, rfl | ⟨_, rfl⟩⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨by simp [b22Choices], Or.inl rfl⟩
        · refine ⟨?_, Or.inr ⟨hgn, rfl⟩⟩
          unfold b22Choices
          exact mem_insert_of_mem (mem_biUnion.mpr ⟨g, mem_Icc.mpr ⟨hg1, hgn⟩, by simp⟩)
    rw [hset, Finset.sum_pair (by simp)]
    simp only [choiceW]
    ring
  · rw [if_neg hgn]
    have hset : (b22Choices n).filter (fun α => isIsoChoice pos n M α) =
        ({none} : Finset (Option (ℕ × Bool))) := by
      ext α
      rw [Finset.mem_filter, Finset.mem_singleton]
      unfold isIsoChoice
      constructor
      · rintro ⟨_, rfl | ⟨hle, _⟩⟩
        · rfl
        · exact absurd hle hgn
      · rintro rfl
        exact ⟨by simp [b22Choices], Or.inl rfl⟩
    rw [hset, Finset.sum_singleton]
    rfl

private lemma iso_choice_disjoint (pos n : ℕ) (M : Finset ℕ) (α : Option (ℕ × Bool))
    (hiso : isIsoChoice pos n M α) :
    Disjoint M (forbWinAlt pos α) := by
  rcases hiso with rfl | ⟨hgn, rfl⟩
  · simp [forbWinAlt]
  · have hg1 : 1 ≤ firstGap pos n M := one_le_firstGap pos n M
    have he1 : forbWinAlt pos (some (firstGap pos n M, true)) =
        Icc (pos + 1) (pos + (firstGap pos n M - 1)) := by
      unfold forbWinAlt; dsimp only; congr 1; omega
    rw [he1, disjoint_forb_iff_lt_firstGap pos n M (by omega)]
    omega

/-- Isolated `(B22)` alternatives sum to the own-marks-only isolated stop rule, with last-pivot corollary (`placement.md:61`). -/
theorem b22_linear_iso_proof {Opt R : Type*} [Fintype Opt] [DecidableEq Opt] [CommRing R]
    (opt : Opt → BaseItem R) :
    (∑ x ∈ isoAlt opt, altItemW opt x = ∑ c : Opt, (opt c).trueW (opt c).marks) ∧
    (∀ (c : Opt) (ℓ : Fin (opt c).nLab), (∀ m ∈ (opt c).marks, m ≤ (opt c).labPos ℓ) →
      kAtFirstMark ((opt c).labPos ℓ) ((opt c).labHor ℓ) (opt c).marks
        ((opt c).labKf ℓ) ((opt c).labKinf ℓ) = (opt c).labKinf ℓ) := by
  classical
  refine ⟨?_, ?_⟩
  · unfold isoAlt
    rw [Finset.sum_filter]
    let e : AltItem opt ≃ (c : Opt) × {σ // (opt c).InternOK σ} :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum_e :
        (∑ x : AltItem opt, if (opt x.1.1).AllIso x.1.2 then altItemW opt x else 0) =
        ∑ y : (c : Opt) × {σ // (opt c).InternOK σ},
          if (opt y.1).AllIso y.2.1 then (opt y.1).altW y.2.1 else 0 :=
      Fintype.sum_equiv e _ _ (fun x => by cases x; rfl)
    rw [hsum_e, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    set b := opt c
    have hsum_sub : (∑ σ : {σ // b.InternOK σ}, if b.AllIso σ.1 then b.altW σ.1 else 0) =
        ∑ σ ∈ b.internChoices, if b.AllIso σ then b.altW σ else 0 := by
      have hmem : ∀ σ, σ ∈ b.internChoices ↔ b.InternOK σ := fun σ => by
        simp only [BaseItem.internChoices, mem_filter, Fintype.mem_piFinset, BaseItem.InternOK]
      rw [← Finset.sum_coe_sort b.internChoices]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun σ => (hmem σ).symm)) _ _ (fun _ => rfl)
    rw [hsum_sub]
    have hpi_eq : b.internChoices.filter b.AllIso =
        Fintype.piFinset fun ℓ : Fin b.nLab =>
          (b22Choices (b.labHor ℓ)).filter fun α => isIsoChoice (b.labPos ℓ) (b.labHor ℓ) b.marks α := by
      ext σ
      simp only [BaseItem.internChoices, mem_filter, Fintype.mem_piFinset, BaseItem.AllIso]
      constructor
      · rintro ⟨⟨hch, _⟩, hiso⟩ ℓ
        exact ⟨hch ℓ, hiso ℓ⟩
      · intro h
        refine ⟨⟨fun ℓ => (h ℓ).1, ?_⟩, fun ℓ => (h ℓ).2⟩
        unfold BaseItem.forb
        rw [Finset.disjoint_biUnion_right]
        intro ℓ _
        exact iso_choice_disjoint (b.labPos ℓ) (b.labHor ℓ) b.marks (σ ℓ) (h ℓ).2
    rw [← Finset.sum_filter, hpi_eq]
    unfold BaseItem.altW BaseItem.trueW
    rw [← Finset.mul_sum, ← Finset.prod_univ_sum]
    congr 1
    exact Finset.prod_congr rfl fun ℓ _ =>
      single_iso_sum (b.labPos ℓ) (b.labHor ℓ) b.marks (b.labKf ℓ) (b.labKinf ℓ)
  · intro c ℓ hlast
    unfold kAtFirstMark firstGap
    have hempty : ¬ ((Icc 1 ((opt c).labHor ℓ)).filter fun g =>
        (opt c).labPos ℓ + g ∈ (opt c).marks).Nonempty := by
      rintro ⟨g, hg⟩
      rw [mem_filter, mem_Icc] at hg
      have hle := hlast _ hg.2
      omega
    rw [dif_neg hempty]
    simp

end CritFPTAS.SCPlace.N

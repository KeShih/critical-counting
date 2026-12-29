import CritFPTAS.SCPlaceDefs

/-!
# Node proof `b24_alt_cover_and_load` (`SCPlaceN_b24_alt_cover_and_load`)

Proves `SCPlace.N.b24_alt_cover_and_load` verbatim (`placement.md:74–78`, reusing `SCCube.b24`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset Real
open CritFPTAS.SCCube (PlacementSys b24C)

/-- `(B24)` bridge for `PlacementSys ↥U` and enlarged-support radius factorization for `altPlacementSys` (`placement.md:74–78`). -/
theorem b24_alt_cover_and_load_proof :
    (∀ {Item : Type*} [Fintype Item] [DecidableEq Item] (U : Finset ℕ) (S : PlacementSys ↥U Item)
        (η η' : ℝ), 0 < η' →
        ∀ (w : Item → ℝ), (∀ C, 0 ≤ w C) →
        ∀ (P : Item → Finset ℤ) (rad : Item → ℤ → ℝ) (p : ℤ → ℝ),
        (∀ C, ∀ i ∈ S.supp C, ∃ j ∈ P C, |((i.1 : ℤ) - j : ℝ)| ≤ rad C j) →
        (∀ j, ∑ C, (if j ∈ P C then S.vw η w C * Real.exp (η' * rad C j) else 0) ≤ p j) →
        (∀ i : ↥U, S.load η w Finset.univ i ≤
          ∑ j ∈ Finset.univ.biUnion P, Real.exp (-η' * |((i.1 : ℤ) - j : ℝ)|) * p j) ∧
        S.Qsum η w Finset.univ ≤ b24C η' * ∑ j ∈ Finset.univ.biUnion P, p j ^ 2) ∧
    (∀ {Opt R : Type*} [Fintype Opt] [DecidableEq Opt] [CommRing R] (U : Finset ℕ)
        (opt : Opt → BaseItem R) (hU : ∀ x : AltItem opt, (opt x.1.1).enlSupp x.1.2 ⊆ U)
        (P₀ : Opt → Finset ℕ) (rad₀ : Opt → ℕ → ℝ) (η η' : ℝ),
        0 ≤ η → 0 ≤ η' →
        (∀ c, ∀ j ∈ P₀ c, 0 ≤ rad₀ c j) →
        (∀ c, ∀ i ∈ (opt c).origSupp, ∃ j ∈ P₀ c, |((i : ℤ) - (j : ℤ) : ℝ)| ≤ rad₀ c j) →
        (∀ c (ℓ : Fin (opt c).nLab), (opt c).labPos ℓ ∈ P₀ c) →
        ∀ (w : AltItem opt → ℝ), (∀ x, 0 ≤ w x) →
        ∀ (x : AltItem opt),
          (∀ i ∈ (altPlacementSys U opt hU).supp x,
            ∃ j ∈ P₀ x.1.1, |((i.1 : ℤ) - (j : ℤ) : ℝ)| ≤ radEnl opt rad₀ x j) ∧
          (∀ j : ℕ, (altPlacementSys U opt hU).vw η w x * Real.exp (η' * radEnl opt rad₀ x j) ≤
            Real.exp (η * ((opt x.1.1).origSupp.card : ℝ) + η' * rad₀ x.1.1 j) *
              (∏ ℓ : Fin (opt x.1.1).nLab, Real.exp ((η + η') * (altHor (x.1.2 ℓ) : ℝ))) * w x)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro Item _ _ U S η η' hη' w hw P rad p hcov hp
    let suppZ : Item → Finset ℤ := fun C => (S.supp C).image fun i : ↥U => (i.1 : ℤ)
    let v : Item → ℝ := fun C => S.vw η w C
    have hv : ∀ C, 0 ≤ v C := fun C => mul_nonneg (Real.exp_pos _).le (hw C)
    have hcovZ : ∀ C, ∀ z ∈ suppZ C, ∃ j ∈ P C, |((z - j : ℤ) : ℝ)| ≤ rad C j := by
      intro C z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      obtain ⟨j, hj, hle⟩ := hcov C i hi
      exact ⟨j, hj, by simpa using hle⟩
    have hb24 := SCCube.b24 suppZ P rad v η' hη' hv hcovZ p hp
    have hmemZ : ∀ (C : Item) (i : ↥U), ((i.1 : ℤ) ∈ suppZ C) ↔ i ∈ S.supp C := by
      intro C i
      simp only [suppZ, mem_image]
      constructor
      · rintro ⟨i', hi', heq⟩
        have hval : i'.1 = i.1 := Int.ofNat.inj heq
        have : i' = i := Subtype.ext hval
        rwa [← this]
      · intro hi
        exact ⟨i, hi, rfl⟩
    have hload : ∀ i : ↥U, S.load η w Finset.univ i =
        ∑ C, if (i.1 : ℤ) ∈ suppZ C then v C else 0 := by
      intro i
      unfold PlacementSys.load
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [if_congr (hmemZ C i).symm rfl rfl]
    refine ⟨fun i => ?_, ?_⟩
    · rw [hload i]
      simpa using hb24.1 (i.1 : ℤ)
    · have hQ : S.Qsum η w Finset.univ =
          ∑ z ∈ U.image (fun n : ℕ => (n : ℤ)), (∑ C, if z ∈ suppZ C then v C else 0) ^ 2 := by
        unfold PlacementSys.Qsum
        rw [Finset.sum_image (g := fun n : ℕ => (n : ℤ))
          (fun _ _ _ _ h => Int.natCast_inj.mp h)]
        rw [← Finset.sum_coe_sort U]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hload i]
      rw [hQ]
      exact hb24.2 (U.image fun n : ℕ => (n : ℤ))
  · intro Opt R _ _ _ U opt hU P₀ rad₀ η η' hη hη' hrad₀ hcov₀ hpos w hw x
    set c := x.1.1
    set σ := x.1.2
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi_enl : i.1 ∈ (opt c).enlSupp σ := mem_liftU.mp hi
      unfold BaseItem.enlSupp at hi_enl
      rcases mem_union.mp hi_enl with horig | hwin
      · obtain ⟨j, hj, hle⟩ := hcov₀ c i.1 horig
        refine ⟨j, hj, hle.trans ?_⟩
        unfold radEnl
        have hsum0 : (0 : ℝ) ≤ ∑ ℓ : Fin (opt c).nLab, (altHor (σ ℓ) : ℝ) :=
          Finset.sum_nonneg fun ℓ _ => Nat.cast_nonneg _
        linarith
      · obtain ⟨ℓ₀, -, hℓ₀⟩ := mem_biUnion.mp hwin
        refine ⟨(opt c).labPos ℓ₀, hpos c ℓ₀, ?_⟩
        cases hσ : σ ℓ₀ with
        | none =>
          rw [hσ] at hℓ₀
          simp [suppWinAlt] at hℓ₀
        | some p =>
          cases p with
          | mk h b =>
            rw [hσ] at hℓ₀
            simp only [suppWinAlt, mem_Icc] at hℓ₀
            have habs : |((i.1 : ℤ) - ((opt c).labPos ℓ₀ : ℤ) : ℝ)| ≤ (h : ℝ) := by
              rw [abs_of_nonneg (by push_cast; linarith [show ((opt c).labPos ℓ₀ : ℝ) + 1 ≤ (i.1 : ℝ) by exact_mod_cast hℓ₀.1])]
              push_cast
              have hle : (i.1 : ℝ) ≤ ((opt c).labPos ℓ₀ : ℝ) + (h : ℝ) := by exact_mod_cast hℓ₀.2
              linarith
            have hle_sum : (h : ℝ) ≤ ∑ ℓ : Fin (opt c).nLab, (altHor (σ ℓ) : ℝ) := by
              have hterm : (altHor (σ ℓ₀) : ℝ) = (h : ℝ) := by simp [hσ, altHor]
              rw [← hterm]
              exact Finset.single_le_sum (f := fun ℓ : Fin (opt c).nLab => (altHor (σ ℓ) : ℝ))
                (fun ℓ _ => Nat.cast_nonneg _) (mem_univ ℓ₀)
            unfold radEnl
            have hr0 : 0 ≤ rad₀ c ((opt c).labPos ℓ₀) := hrad₀ c _ (hpos c ℓ₀)
            linarith
    · intro j
      unfold PlacementSys.vw radEnl
      have hcard : ((altPlacementSys U opt hU).supp x).card ≤
          (opt c).origSupp.card + ∑ ℓ : Fin (opt c).nLab, altHor (σ ℓ) := by
        change (liftU U ((opt c).enlSupp σ)).card ≤ _
        rw [card_liftU (hU x)]
        unfold BaseItem.enlSupp
        calc ((opt c).origSupp ∪ Finset.univ.biUnion fun ℓ => suppWinAlt ((opt c).labPos ℓ) (σ ℓ)).card
            ≤ (opt c).origSupp.card +
                (Finset.univ.biUnion fun ℓ => suppWinAlt ((opt c).labPos ℓ) (σ ℓ)).card :=
              Finset.card_union_le _ _
          _ ≤ (opt c).origSupp.card +
                ∑ ℓ : Fin (opt c).nLab, (suppWinAlt ((opt c).labPos ℓ) (σ ℓ)).card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
          _ = (opt c).origSupp.card + ∑ ℓ : Fin (opt c).nLab, altHor (σ ℓ) := by
              simp_rw [card_suppWinAlt]
      have hcardR : (((altPlacementSys U opt hU).supp x).card : ℝ) ≤
          ((opt c).origSupp.card : ℝ) + ∑ ℓ : Fin (opt c).nLab, (altHor (σ ℓ) : ℝ) := by
        exact_mod_cast hcard
      have hexp : Real.exp (η * (((altPlacementSys U opt hU).supp x).card : ℝ)) ≤
          Real.exp (η * (((opt c).origSupp.card : ℝ) +
            ∑ ℓ : Fin (opt c).nLab, (altHor (σ ℓ) : ℝ))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcardR hη)
      have hprod : ∏ ℓ : Fin (opt c).nLab, Real.exp ((η + η') * (altHor (σ ℓ) : ℝ)) =
          Real.exp ((η + η') * ∑ ℓ : Fin (opt c).nLab, (altHor (σ ℓ) : ℝ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
      calc Real.exp (η * (((altPlacementSys U opt hU).supp x).card : ℝ)) * w x *
              Real.exp (η' * (rad₀ c j + ∑ ℓ : Fin (opt c).nLab, (altHor (σ ℓ) : ℝ)))
          ≤ Real.exp (η * (((opt c).origSupp.card : ℝ) +
              ∑ ℓ : Fin (opt c).nLab, (altHor (σ ℓ) : ℝ))) * w x *
              Real.exp (η' * (rad₀ c j + ∑ ℓ : Fin (opt c).nLab, (altHor (σ ℓ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (hw x)) (Real.exp_pos _).le
        _ = (Real.exp (η * (((opt c).origSupp.card : ℝ) +
                ∑ ℓ : Fin (opt c).nLab, (altHor (σ ℓ) : ℝ))) *
              Real.exp (η' * (rad₀ c j + ∑ ℓ : Fin (opt c).nLab, (altHor (σ ℓ) : ℝ)))) * w x := by ring
        _ = Real.exp (η * ((opt c).origSupp.card : ℝ) + η' * rad₀ c j) *
              Real.exp ((η + η') * ∑ ℓ : Fin (opt c).nLab, (altHor (σ ℓ) : ℝ)) * w x := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2; ring
        _ = Real.exp (η * ((opt c).origSupp.card : ℝ) + η' * rad₀ c j) *
              (∏ ℓ : Fin (opt c).nLab, Real.exp ((η + η') * (altHor (σ ℓ) : ℝ))) * w x := by
            rw [hprod]

end CritFPTAS.SCPlace.N

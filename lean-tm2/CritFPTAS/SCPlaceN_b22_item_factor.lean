import CritFPTAS.SCPlaceDefs
import CritFPTAS.SCPlaceN_b22_single_expand

/-!
# Node proof `b22_item_factor` (`SCPlaceN_b22_item_factor`)

Proves `SCPlace.N.b22_item_factor` verbatim (`placement.md:59`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset

/-- Single-item multi-label `(B22)` product factorization over `internChoices` (`placement.md:59`). -/
theorem b22_item_factor_proof {R : Type*} [CommRing R] (b : BaseItem R) (M : Finset ℕ)
    (hM : b.marks ⊆ M) :
    b.trueW M = ∑ σ ∈ b.internChoices, if Disjoint M (b.forb σ) then b.altW σ else 0 := by
  classical
  unfold BaseItem.trueW BaseItem.altW
  have hfac : ∀ ℓ : Fin b.nLab,
      kAtFirstMark (b.labPos ℓ) (b.labHor ℓ) M (b.labKf ℓ) (b.labKinf ℓ) =
        ∑ α ∈ b22Choices (b.labHor ℓ),
          if Disjoint M (forbWinAlt (b.labPos ℓ) α) then
            choiceW (b.labKf ℓ) (b.labKinf ℓ) α
          else 0 :=
    fun ℓ => (b22_single_expand_proof (b.labPos ℓ) (b.labHor ℓ) M (b.labKf ℓ) (b.labKinf ℓ)).2
  simp_rw [hfac]
  rw [Finset.prod_univ_sum (fun ℓ : Fin b.nLab => b22Choices (b.labHor ℓ))
    (fun ℓ α => if Disjoint M (forbWinAlt (b.labPos ℓ) α) then choiceW (b.labKf ℓ) (b.labKinf ℓ) α else 0),
    Finset.mul_sum]
  have hterm : ∀ σ : Fin b.nLab → Option (ℕ × Bool),
      b.baseW * ∏ ℓ : Fin b.nLab,
          (if Disjoint M (forbWinAlt (b.labPos ℓ) (σ ℓ)) then
            choiceW (b.labKf ℓ) (b.labKinf ℓ) (σ ℓ)
           else 0) =
      if Disjoint M (b.forb σ) then
        b.baseW * ∏ ℓ : Fin b.nLab, choiceW (b.labKf ℓ) (b.labKinf ℓ) (σ ℓ)
      else 0 := by
    intro σ
    rw [prod_ite_zero]
    have hiff : (∀ ℓ ∈ (Finset.univ : Finset (Fin b.nLab)),
        Disjoint M (forbWinAlt (b.labPos ℓ) (σ ℓ))) ↔ Disjoint M (b.forb σ) := by
      unfold BaseItem.forb
      rw [Finset.disjoint_biUnion_right]
    by_cases hdis : Disjoint M (b.forb σ)
    · rw [if_pos (hiff.mpr hdis), if_pos hdis]
    · rw [if_neg (fun h => hdis (hiff.mp h)), if_neg hdis, mul_zero]
  simp_rw [hterm]
  unfold BaseItem.internChoices
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hdis : Disjoint M (b.forb σ)
  · have hown : Disjoint b.marks (b.forb σ) := Disjoint.mono_left hM hdis
    simp [hdis, hown]
  · simp [hdis]

end CritFPTAS.SCPlace.N

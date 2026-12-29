import CritFPTAS.SCPlaceDefs

/-!
# Node proof `b22_single_expand` (`SCPlaceN_b22_single_expand`)

Proves `SCPlace.N.b22_single_expand` verbatim (`placement.md:51–57`, reusing root `SCProb.telescope_first`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset

/-- Single-label `(B22)` telescoping and `b22Choices` sum over any `CommRing` (`placement.md:51–57`). -/
theorem b22_single_expand_proof {R : Type*} [CommRing R] (pos n : ℕ) (M : Finset ℕ)
    (Kf : ℕ → R) (Kinf : R) :
    kAtFirstMark pos n M Kf Kinf =
      Kinf + ∑ h ∈ Icc 1 n, (Kf h - Kinf) *
        ((if Disjoint M (forbWinAlt pos (some (h, true))) then (1 : R) else 0) -
          (if Disjoint M (forbWinAlt pos (some (h, false))) then (1 : R) else 0)) ∧
    kAtFirstMark pos n M Kf Kinf =
      ∑ α ∈ b22Choices n, if Disjoint M (forbWinAlt pos α) then choiceW Kf Kinf α else 0 := by
  have h1 : kAtFirstMark pos n M Kf Kinf =
      Kinf + ∑ h ∈ Icc 1 n, (Kf h - Kinf) *
        ((if Disjoint M (forbWinAlt pos (some (h, true))) then (1 : R) else 0) -
          (if Disjoint M (forbWinAlt pos (some (h, false))) then (1 : R) else 0)) := by
    have hg1 : 1 ≤ firstGap pos n M := one_le_firstGap pos n M
    have htel := SCProb.telescope_first Kf Kinf (n := n) hg1
    have hterm : ∀ h ∈ Icc 1 n,
        (Kf h - Kinf) *
          ((if Disjoint M (forbWinAlt pos (some (h, true))) then (1 : R) else 0) -
            (if Disjoint M (forbWinAlt pos (some (h, false))) then (1 : R) else 0)) =
        (if h - 1 < firstGap pos n M then Kf h - Kinf else 0) -
          (if h < firstGap pos n M then Kf h - Kinf else 0) := by
      intro h hh
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hhn : h ≤ n := (Finset.mem_Icc.mp hh).2
      have he1 : forbWinAlt pos (some (h, true)) = Icc (pos + 1) (pos + (h - 1)) := by
        unfold forbWinAlt; dsimp only; congr 1; omega
      have he2 : forbWinAlt pos (some (h, false)) = Icc (pos + 1) (pos + h) := rfl
      simp only [he1, he2,
        disjoint_forb_iff_lt_firstGap pos n M (by omega : h - 1 ≤ n),
        disjoint_forb_iff_lt_firstGap pos n M hhn]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, htel]
    unfold kAtFirstMark
    split_ifs <;> ring
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold b22Choices
  have hnone : none ∉ (Icc 1 n).biUnion fun h => ({some (h, true), some (h, false)} : Finset (Option (ℕ × Bool))) := by
    simp
  rw [Finset.sum_insert hnone]
  have hdisj : Set.PairwiseDisjoint (Icc 1 n : Set ℕ)
      (fun h => ({some (h, true), some (h, false)} : Finset (Option (ℕ × Bool)))) := by
    intro a _ b _ hab
    change Disjoint ({some (a, true), some (a, false)} : Finset (Option (ℕ × Bool)))
      {some (b, true), some (b, false)}
    rw [Finset.disjoint_left]
    intro x ha hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb | hb <;> simp_all
  rw [Finset.sum_biUnion hdisj]
  simp only [forbWinAlt, disjoint_empty_right, ↓reduceIte, choiceW]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  have hne : (some (h, true) : Option (ℕ × Bool)) ≠ some (h, false) := by simp
  rw [Finset.sum_pair hne]
  by_cases h1 : Disjoint M (Icc (pos + 1) (pos + h - 1)) <;>
    by_cases h2 : Disjoint M (Icc (pos + 1) (pos + h)) <;>
    simp [h1, h2]

end CritFPTAS.SCPlace.N

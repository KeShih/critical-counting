import CritFPTAS.SCPlaceDefs
import CritFPTAS.SCPlaceN_b22_single_expand

/-!
# Node proof `b22_change_and_arrow` (`SCPlaceN_b22_change_and_arrow`)

Proves `SCPlace.N.b22_change_and_arrow` verbatim (`placement.md:49, 57`; `cover.md:70`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset

/-- `(B22)` `(Z4)`-change linearity and commutativity with `SC.Cover.arrowSum` (`placement.md:49, 57`; `cover.md:70`). -/
theorem b22_change_and_arrow_proof :
    (∀ {R : Type*} [CommRing R] (pos n : ℕ) (M : Finset ℕ) (Kf dKf : ℕ → R) (Kinf dKinf : R),
      kAtFirstMark pos n M (fun h => Kf h + dKf h) (Kinf + dKinf) =
        (Kinf + dKinf) + ∑ h ∈ Icc 1 n, ((Kf h - Kinf) + (dKf h - dKinf)) *
          ((if Disjoint M (forbWinAlt pos (some (h, true))) then (1 : R) else 0) -
            (if Disjoint M (forbWinAlt pos (some (h, false))) then (1 : R) else 0))) ∧
    (∀ {Tag : Type} [Fintype Tag] [DecidableEq Tag] (C : SC.Cover.CoverInst Tag) (ε : ℝ) (M20 : ℕ)
        (F : (C.Dm → C.St) → Prop) (pos n : ℕ) (M : Finset ℕ) (Kf : ℕ → ℂ) (Kinf : ℂ),
      SC.Cover.arrowSum C ε M20 (kAtFirstMark pos n M Kf Kinf) F =
        ∑ α ∈ b22Choices n, SC.Cover.arrowSum C ε M20
          (if Disjoint M (forbWinAlt pos α) then choiceW Kf Kinf α else 0) F) := by
  refine ⟨?_, ?_⟩
  · intro R _ pos n M Kf dKf Kinf dKinf
    rw [(b22_single_expand_proof pos n M (fun h => Kf h + dKf h) (Kinf + dKinf)).1]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  · intro Tag _ _ C ε M20 F pos n M Kf Kinf
    classical
    unfold SC.Cover.arrowSum
    rw [(b22_single_expand_proof pos n M Kf Kinf).2]
    have hstep : ∀ f ∈ C.arrows,
        ∑ a : Tag → SC.Cover.Grid M20,
          (SC.Cover.lawT ε M20 a : ℂ) *
            ((if F f then ∑ α ∈ b22Choices n,
                if Disjoint M (forbWinAlt pos α) then choiceW Kf Kinf α else 0
              else 0) * SC.Cover.facT ε M20 C.demM C.othN a) =
        ∑ α ∈ b22Choices n, ∑ a : Tag → SC.Cover.Grid M20,
          (SC.Cover.lawT ε M20 a : ℂ) *
            ((if F f then if Disjoint M (forbWinAlt pos α) then choiceW Kf Kinf α else 0
              else 0) * SC.Cover.facT ε M20 C.demM C.othN a) := by
      intro f _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hf : F f
      · simp only [hf, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
      · simp [hf]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]

end CritFPTAS.SCPlace.N

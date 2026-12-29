import CritFPTAS.SCB25XDefs

/-!
# SC-B25 addendum node `bareVtx_eq_pivAt` (`AHPivotData.lean:136`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi

/-- Proof of node `bareVtx_eq_pivAt` (`AHPivotData.lean:136`). -/
theorem bareVtx_eq_pivAt_proof {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (s : ℕ) (hs : s < t) :
    bareVtx P w s = AH.pivAt P w ⟨s, hs⟩ := by
  have key : ∀ (x : Σ t' : ℕ, Word d t') (hx : x.1 = s),
      (∀ i (hi : i < x.1), x.2 ⟨i, hi⟩ = wordPref w s hs.le ⟨i, by omega⟩) →
      P.bareRun x.2 = P.bareRun (wordPref w s hs.le) := by
    rintro ⟨k, v⟩ hx hv
    simp only at hx
    subst hx
    congr 1
    funext i
    exact hv i.1 i.2
  have hfst : (stepHist t w (Fin.rev ⟨s, hs⟩)).1 = s := by
    rw [stepHist_fst]; simp [Fin.rev]; omega
  have hrun : P.bareRun (stepHist t w (Fin.rev ⟨s, hs⟩)).2 = P.bareRun (wordPref w s hs.le) := by
    refine key _ hfst fun i hi => ?_
    rw [stepHist_snd]
    simp only [wordPref]
    congr 1
    ext
    simp [Fin.rev]
    omega
  unfold bareVtx AH.pivAt AH.bareAt
  rw [dif_pos hs.le, hrun]
  rfl

end CritFPTAS.SCB25

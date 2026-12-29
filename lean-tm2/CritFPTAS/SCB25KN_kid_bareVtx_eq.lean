import CritFPTAS.SCB25KDefs
import CritFPTAS.SCB25XN_bareVtx_eq_pivAt

/-!
# SC-B25 K-layer node `kid_bareVtx_eq` (`KIDDefs.lean:53`; `SCB25Defs.lean:99`)

Proof adapted from the statement review's probe `scratch/cl-review-scb25/try/BareVtxSame.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

/-- Proof of node `kid_bareVtx_eq` (`KIDDefs.lean:53`). -/
theorem kid_bareVtx_eq_proof {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) :
    (∀ i, SC.KID.bareVtx P w i = bareVtx P w i) ∧
    (SC.KID.BarePathSimple P w ↔
      ∀ i j : ℕ, i ≤ t → j ≤ t → bareVtx P w i = bareVtx P w j → i = j) := by
  have h : ∀ i, SC.KID.bareVtx P w i = bareVtx P w i := by
    intro i
    unfold SC.KID.bareVtx
    split_ifs with h1 h2
    · exact (bareVtx_eq_pivAt_proof P w i h1).symm
    · subst h2
      unfold bareVtx
      rw [dif_pos le_rfl, wordPref_self]
      cases P.bareRun w <;> rfl
    · unfold bareVtx
      rw [dif_neg (by omega)]
  refine ⟨h, ?_⟩
  unfold SC.KID.BarePathSimple
  simp only [h]

end CritFPTAS.SCB25

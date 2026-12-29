import CritFPTAS.SCB25KDefs

/-!
# SC-B25 K-layer node `m4CountIface_of_stmt` (`SCTiesDefs.lean:696`; `ties.md:67`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

/-- Proof of node `m4CountIface_of_stmt` (`SCTiesDefs.lean:696`). -/
theorem m4CountIface_of_stmt_proof (hM4 : SCTies.M4CountStmt) {ε Cε : ℝ} {Cm : ℕ} (hε : 0 < ε)
    (hCε : 1 ≤ Cε) (hCm : 1 ≤ Cm) {Tm Lst WordInst Desc : Type} [LinearOrder Tm] [DecidableEq Tm]
    [Fintype Lst] [DecidableEq Lst] [DecidableEq Desc]
    (M : SCTies.MarkedListSys Tm Lst WordInst Desc)
    (hdeg : ∀ L : Lst, ∀ w ∈ M.items L,
      1 ≤ M.dDeg (M.wDesc w) ∧ (M.wMarks w).card ≤ Cm * M.dDeg (M.wDesc w))
    (hcnt : ∀ (k l : ℕ) (F : Finset Desc),
      (∀ D ∈ F, (∃ L : Lst, ∃ w ∈ M.items L, M.wDesc w = D) ∧ M.dDeg D = k ∧ M.dLen D = l) →
        (F.card : ℝ) ≤ Cε ^ (1 + k) * Real.exp (ε * (l : ℝ))) :
    M4CountIface M.T (fun L => SCTies.m4Weight (SCTies.m4WeightBase ε Cε Cm) ε (M.totDeg L) (M.totLen L)) := by
  refine ⟨fun L => SCTies.m4Weight_pos ?_ ε _ _, fun T₀ => hM4 ε Cε Cm hε hCε hCm M hdeg hcnt T₀⟩
  exact lt_of_lt_of_le one_pos (SCTies.m4WeightBase_ge_one ε Cε Cm)

end CritFPTAS.SCB25

import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `score_meas` (`levels.md:261`). -/
theorem score_meas_proof {d : ℕ} : ScoreMeasStmt d := by
  intro V _ _ m P Qd n T t Ω Sp St _ σf τf ES R C18 cX Zw hS
  unfold bareE
  refine Finset.measurable_sum _ fun w _ => ?_
  by_cases hw : (P.bareRun w).isSome = true
  · simp only [hw, if_true]
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun ρ _ => Measurable.const_mul ?_ _
    refine Measurable.exp (Measurable.const_mul ?_ _)
    refine Measurable.add ?_ measurable_const
    exact Finset.measurable_sum (s := range R)
      (f := fun (r : ℕ) η => Real.exp (-((C18 + 1) * (r : ℝ))) * (evCnt (ES w (σf η) (τf η)) r : ℝ))
      fun r _ => (hS w r).const_mul _
  · simp only [hw]
    exact measurable_const

end CritFPTAS.RD14L.N

import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `integrand_meas` (`packets.md:11`). -/
theorem integrand_meas_proof {d : ℕ} : IntegrandMeasStmt d := by
  intro V _ _ m P Qd n T t Qlen B S c₀ hS
  have hR : ∀ (w : Word d t) (ρ : Fin t → Fin m) (h : S.Hd),
      Measurable (fun η => S.reqCount B w ρ η h) := by
    intro w ρ h
    classical
    unfold ReqSys.reqCount
    refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ => ?_
    simp_rw [Finset.sum_filter]
    refine Finset.measurable_sum _ fun x _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hS w ρ h j i _))
  unfold bareE
  refine Finset.measurable_sum _ fun w _ => ?_
  by_cases hw : (P.bareRun w).isSome = true
  · simp only [hw, if_true]
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun ρ _ => Measurable.const_mul ?_ _
    exact Finset.measurable_sum _ fun h _ => ((hR w ρ h).const_mul c₀).exp.const_mul _
  · simp only [hw]
    exact measurable_const

end CritFPTAS.RD14L.N

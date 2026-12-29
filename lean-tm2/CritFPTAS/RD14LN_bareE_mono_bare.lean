import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `bareE_mono_bare` (`combination.md:23`). -/
theorem bareE_mono_bare_proof {d : ℕ} : BareEMonoStmt d := by
  intro V _ _ m P Qd n T t F G hFG
  unfold bareE
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs with hw
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ =>
      mul_le_mul_of_nonneg_left (hFG w hw ρ) (postW_nonneg Qd w ρ)) ?_
    refine mul_nonneg (by unfold mass; positivity) ?_
    unfold maskBare; split_ifs <;> norm_num
  · exact le_rfl

end CritFPTAS.RD14L.N

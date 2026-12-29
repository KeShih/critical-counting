import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `hlaw_avg` (`packets.md:15`). -/
theorem hlaw_avg_proof : HLawAvgStmt := by
  intro ι _ p R c₀ M hp hp1 hR
  calc ∑ i, p i * Real.exp (c₀ * R i) ≤ ∑ i, p i * Real.exp M :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hR i)) (hp i)
    _ = (∑ i, p i) * Real.exp M := by rw [Finset.sum_mul]
    _ ≤ 1 * Real.exp M := mul_le_mul_of_nonneg_right hp1 (Real.exp_pos M).le
    _ = Real.exp M := one_mul _

end CritFPTAS.RD14L.N

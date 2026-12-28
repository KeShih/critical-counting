import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `exp_shape` (`packets.md:11`). -/
theorem exp_shape_proof : ExpShapeStmt := by
  intro K hK n s T hs0 hs1 hT
  have hL1 : 1 ≤ scaleL n s := one_le_scaleL n hs0 hs1
  have hb : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hlogb : Real.log (2 * (n : ℝ) + 2) ≤ scaleL n s := by
    unfold scaleL
    apply Real.log_le_log hb
    rw [le_div_iff₀ hs0]
    nlinarith
  rcases hK.eq_or_lt with h0 | hpos
  · subst h0
    rw [zero_mul, zero_mul]
    exact (Real.exp_pos _).le
  · have hm : 0 ≤ max 0 (Real.log K) := le_max_left _ _
    have hlogK : Real.log K ≤ max 0 (Real.log K) := le_max_right _ _
    have e : K * (2 * (n : ℝ) + 2) ^ K * Real.exp (K * T) =
        Real.exp (Real.log K + Real.log (2 * (n : ℝ) + 2) * K + K * T) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hpos, Real.rpow_def_of_pos hb]
    rw [e]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left hlogb hK
    have h2 := mul_le_mul_of_nonneg_left hL1 hm
    have h3 := mul_nonneg hm hT
    nlinarith

end CritFPTAS.RD14L.N

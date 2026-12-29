import CritFPTAS.RD12LDefs

/-!
# RD12 node `budget`: proof (`RD12LN_budget`, sorry-free)

Frozen statement: `RD12LNodes.lean` (`CritFPTAS.RD12L.N.budget`); design log `reports/RD12-design.md` §4.
-/

namespace CritFPTAS.RD12L.N

open Finset CritFPTAS.Probe2A6A4

/-- N-BUDGET proof: linear arithmetic (`readout.md:39`; PARAMS-SC.md:215). -/
theorem budget_proof : BudgetStmt := by
  intro ηW ε₁ εA Ctag ε p hε hηW hε₁ hA
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hp1 : (0 : ℝ) < 4 * ((p : ℝ) + 1) := by positivity
  have htp : (p : ℝ) * rd12Tp p ε ≤ ε / 4 := by
    unfold rd12Tp
    rw [mul_div_assoc', div_le_div_iff₀ hp1 (by norm_num : (0:ℝ) < 4)]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold rd12Tilt; linarith
  · unfold rd12Tilt; linarith
  · linarith
  · unfold rd12Tp; positivity
  · unfold rd12Tilt; positivity

end CritFPTAS.RD12L.N

import CritFPTAS.SCB26V1Defs

/-!
# SC-B26 v1 node proof: `b26ScoreInt_mono`

Proves `SCB26.N.b26ScoreInt_mono` (`SCB26V1Nodes.lean:29`; `combination.md:25`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB26.N

open Finset Real MeasureTheory
open CritFPTAS.SCB26

/-- Node proof for `b26ScoreInt_mono` (`combination.md:25`). -/
theorem b26ScoreInt_mono_proof {d : ℕ} (hd : 2 ≤ d) : ScoreIntMonoStmt d := by
  intro V _ _ m P Qd n T t Ω _ μ X c C C' hC hCC' hS
  refine ⟨hS.1, ?_⟩
  have hC' : 0 ≤ C' := hC.trans hCC'
  have hbase : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rcases lt_or_ge T 0 with hT | hT
  · have h0 : (fun η => AH.bareE P Qd n T t (fun w _ => Real.exp (c * X w η))) = fun _ => 0 :=
      funext fun η => AH.bareE_eq_zero_of_neg' P Qd n hT t _
    rw [h0, integral_zero]
    positivity
  · refine hS.2.trans ?_
    have h1 : (2 * (n : ℝ) + 2) ^ C ≤ (2 * (n : ℝ) + 2) ^ C' :=
      Real.rpow_le_rpow_of_exponent_le hbase hCC'
    have h2 : Real.exp (C * T) ≤ Real.exp (C' * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCC' hT)
    have h3 : 0 ≤ (2 * (n : ℝ) + 2) ^ C := by positivity
    calc C * (2 * (n : ℝ) + 2) ^ C * Real.exp (C * T)
        ≤ C' * (2 * (n : ℝ) + 2) ^ C' * Real.exp (C' * T) := by
          gcongr

end CritFPTAS.SCB26.N

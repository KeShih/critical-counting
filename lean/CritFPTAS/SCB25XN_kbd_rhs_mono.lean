import CritFPTAS.SCB25XDefs

/-!
# SC-B25 addendum node `kbd_rhs_mono` (`combination.md:16`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi

/-- Proof of node `kbd_rhs_mono` (`combination.md:16`). -/
theorem kbd_rhs_mono_proof (n : ℕ) {T CB CB' : ℝ} (hT : 0 ≤ T) (hCB : 1 ≤ CB) (hle : CB ≤ CB') :
    (CB * (2 * (n : ℝ) + 2) ^ CB * Real.exp (CB * T)) ^ 2 ≤
      (CB' * (2 * (n : ℝ) + 2) ^ CB' * Real.exp (CB' * T)) ^ 2 := by
  have hb : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hCB0 : 0 ≤ CB := by linarith
  have hCB0' : 0 ≤ CB' := by linarith
  have hp0 : 0 ≤ (2 * (n : ℝ) + 2) ^ CB := by positivity
  have hpow : (2 * (n : ℝ) + 2) ^ CB ≤ (2 * (n : ℝ) + 2) ^ CB' :=
    Real.rpow_le_rpow_of_exponent_le hb hle
  have hexp : Real.exp (CB * T) ≤ Real.exp (CB' * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hT)
  have h0 : 0 ≤ CB * (2 * (n : ℝ) + 2) ^ CB * Real.exp (CB * T) := by positivity
  have hmain : CB * (2 * (n : ℝ) + 2) ^ CB * Real.exp (CB * T) ≤
      CB' * (2 * (n : ℝ) + 2) ^ CB' * Real.exp (CB' * T) := by
    apply mul_le_mul (mul_le_mul hle hpow hp0 hCB0') hexp (Real.exp_pos _).le
    positivity
  exact pow_le_pow_left₀ h0 hmain 2

end CritFPTAS.SCB25

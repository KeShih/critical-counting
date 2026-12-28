import CritFPTAS.SCB25XDefs

/-!
# SC-B25 addendum node `b26Int_of_scoreInt` (`combination.md:23`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi

/-- Proof of node `b26Int_of_scoreInt` (`combination.md:23`). -/
theorem b26Int_of_scoreInt_proof {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ)
    {Hid0 A20 : Type} [MeasurableSpace Hid0] [Fintype A20]
    (μ0 : Measure Hid0) (a20Law : A20 → ℝ) (ha0 : ∀ a, 0 ≤ a20Law a) (ha1 : ∑ a, a20Law a = 1)
    (score : Word d t → Hid0 → A20 → ℝ) (cStar C26 : ℝ)
    (h : ∀ a,
      Integrable (fun η₀ => AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a))) μ0 ∧
      ∫ η₀, AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a)) ∂μ0 ≤
        C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)) :
    B26IntIface P Qd n T μ0 a20Law score cStar C26 := by
  have hi : ∀ a ∈ (univ : Finset A20), Integrable (fun η₀ => a20Law a *
      AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a))) μ0 :=
    fun a _ => (h a).1.const_mul (a20Law a)
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul]
  calc ∑ a, a20Law a * ∫ η₀, AH.bareE P Qd n T t (fun w _ => Real.exp (cStar * score w η₀ a)) ∂μ0
      ≤ ∑ a, a20Law a * (C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a).2 (ha0 a)
    _ = C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T) := by
        rw [← sum_mul, ha1, one_mul]

end CritFPTAS.SCB25

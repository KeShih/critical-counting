import CritFPTAS.SCB26V1Defs

/-!
# SC-B26 v1 node proof: `b26IntIface_of_atoms`

Proves `SCB26.N.b26IntIface_of_atoms` (`SCB26V1Nodes.lean:26`; `combination.md:23-26`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB26.N

open Finset Real MeasureTheory
open CritFPTAS.SCB26

/-- Node proof for `b26IntIface_of_atoms` (`combination.md:23-26`, `SCB25Defs.lean:727`). -/
theorem b26IntIface_of_atoms_proof {d : ℕ} (hd : 2 ≤ d) : AtomIfaceStmt d := by
  intro V _ _ m P Qd n T t Hid0 A20 _ _ μ0 a20Law score c C ha0 ha1 hC hA
  have hB0 : 0 ≤ C * (2 * (n : ℝ) + 2) ^ C * Real.exp (C * T) := by positivity
  have hint : ∀ a, Integrable (fun η => AH.bareE P Qd n T t
      (fun w _ => Real.exp (c * score w η a))) μ0 := fun a => (hA a).1
  refine ⟨integrable_finsetSum _ fun a _ => (hint a).const_mul (a20Law a), ?_⟩
  rw [integral_finsetSum _ fun a _ => (hint a).const_mul (a20Law a)]
  calc ∑ a, ∫ η, a20Law a * AH.bareE P Qd n T t (fun w _ => Real.exp (c * score w η a)) ∂μ0
      = ∑ a, a20Law a * ∫ η, AH.bareE P Qd n T t
          (fun w _ => Real.exp (c * score w η a)) ∂μ0 :=
        sum_congr rfl fun a _ => integral_const_mul _ _
    _ ≤ ∑ a, a20Law a * (C * (2 * (n : ℝ) + 2) ^ C * Real.exp (C * T)) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hA a).2 (ha0 a)
    _ = (∑ a, a20Law a) * (C * (2 * (n : ℝ) + 2) ^ C * Real.exp (C * T)) := by
        rw [Finset.sum_mul]
    _ ≤ 1 * (C * (2 * (n : ℝ) + 2) ^ C * Real.exp (C * T)) :=
        mul_le_mul_of_nonneg_right ha1 hB0
    _ = C * (2 * (n : ℝ) + 2) ^ C * Real.exp (C * T) := one_mul _

end CritFPTAS.SCB26.N

import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `geo_union` (`packets.md:94–102`). -/
theorem geo_union_proof {d : ℕ} : GeoUnionStmt d := by
  intro V _ _ P t Z₁ Z₂ Z C₁ C₂ E₁ E₂ hC₁ hC₂ hZ h₁ h₂ w hw r
  obtain ⟨hZ1, hZ2, hZ0⟩ := hZ w hw
  have hcard : evCnt (E₁ w ∪ E₂ w) r ≤ evCnt (E₁ w) r + evCnt (E₂ w) r := by
    unfold evCnt; rw [Finset.filter_union]; exact Finset.card_union_le _ _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have e1 : Real.exp (C₁ * r) ≤ Real.exp ((C₁ + C₂) * r) := Real.exp_le_exp.2 (by nlinarith)
  have e2 : Real.exp (C₂ * r) ≤ Real.exp ((C₁ + C₂) * r) := Real.exp_le_exp.2 (by nlinarith)
  have k1 : C₁ * Real.exp (C₁ * r) * Z₁ w ≤ C₁ * Real.exp ((C₁ + C₂) * r) * Z w :=
    (mul_le_mul_of_nonneg_left hZ1 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hC₁) hZ0)
  have k2 : C₂ * Real.exp (C₂ * r) * Z₂ w ≤ C₂ * Real.exp ((C₁ + C₂) * r) * Z w :=
    (mul_le_mul_of_nonneg_left hZ2 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hC₂) hZ0)
  calc (evCnt (E₁ w ∪ E₂ w) r : ℝ) ≤ (evCnt (E₁ w) r : ℝ) + evCnt (E₂ w) r := by
        exact_mod_cast hcard
    _ ≤ C₁ * Real.exp (C₁ * r) * Z₁ w + C₂ * Real.exp (C₂ * r) * Z₂ w := add_le_add (h₁ w hw r) (h₂ w hw r)
    _ ≤ C₁ * Real.exp ((C₁ + C₂) * r) * Z w + C₂ * Real.exp ((C₁ + C₂) * r) * Z w := add_le_add k1 k2
    _ = (C₁ + C₂) * Real.exp ((C₁ + C₂) * r) * Z w := by ring

end CritFPTAS.RD14L.N

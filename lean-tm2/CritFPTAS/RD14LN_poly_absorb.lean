import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `poly_absorb` (PROBE2-SYNTHESIS §4.1 D2-10). -/
theorem poly_absorb_proof : PolyAbsorbStmt := by
  intro q Dn Cs
  have h1 : 1 + q ≤ 2 ^ q := by
    induction q with
    | zero => simp
    | succ k ih => rw [pow_succ]; linarith
  calc (1 + q) ^ Dn * Cs ^ q ≤ (2 ^ q) ^ Dn * Cs ^ q :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 Dn)
    _ = (2 ^ Dn * Cs) ^ q := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q Dn]

end CritFPTAS.RD14L.N

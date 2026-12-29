import CritFPTAS.RD12LDefs

/-!
# RD12 node `z12_noread`: proof (`RD12LN_z12_noread`, sorry-free)

Frozen statement: `RD12LNodes.lean` (`CritFPTAS.RD12L.N.z12_noread`); design log `reports/RD12-design.md` §4.
-/

namespace CritFPTAS.RD12L.N

open Finset CritFPTAS.Probe2A6A4

open CritFPTAS.SC.Z12 in
/-- N-Z12 proof: root `emitProd_norm_le` with `R = ∅` (`shortening.md:145–157`). -/
theorem z12_noread_proof : Z12NoReadStmt := by
  intro A' L' _ _ _ εZ C hεZ hC J ℓ hℓ hcount u hu D R ω chg hR
  subst hR
  rw [phaseProd_noRead, sum_empty, mul_zero, add_zero]
  exact emitProd_norm_le hεZ hC J ℓ hℓ hcount u hu D ω

end CritFPTAS.RD12L.N

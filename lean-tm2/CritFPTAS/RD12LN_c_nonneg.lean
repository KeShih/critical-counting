import CritFPTAS.RD12LDefs

/-!
# RD12 node `c_nonneg`: proof (`RD12LN_c_nonneg`, sorry-free)

Frozen statement: `RD12LNodes.lean` (`CritFPTAS.RD12L.N.c_nonneg`); design log `reports/RD12-design.md` §4.
-/

namespace CritFPTAS.RD12L.N

open Finset CritFPTAS.Probe2A6A4

/-- N-CNONNEG proof: the probe `r18Const_nonneg` (`readout.md:37`). -/
theorem c_nonneg_proof : RD12CNonnegStmt := by
  intro d hd CW Cpr CU εZ Cside p ε hCpr hCU hε
  unfold rd12C
  exact r18Const_nonneg hd hCpr hCU (by unfold rd12Tilt; positivity)

end CritFPTAS.RD12L.N

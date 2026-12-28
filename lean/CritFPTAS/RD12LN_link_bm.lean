import CritFPTAS.RD12LDefs

/-!
# RD12 node `link_bm`: proof (`RD12LN_link_bm`, sorry-free)

Frozen statement: `RD12LNodes.lean` (`CritFPTAS.RD12L.N.link_bm`); design log `reports/RD12-design.md` §4.
-/

namespace CritFPTAS.RD12L.N

open Finset CritFPTAS.Probe2A6A4

/-- N-LINK proof: `(d⁻¹)^g = (d^g)⁻¹` (`stops.md:73`). -/
theorem link_bm_proof : LinkBmStmt := by
  intro d Ce eps g x hx
  refine hx.trans (le_of_eq ?_)
  unfold SCStops.Bm
  rw [inv_pow]

end CritFPTAS.RD12L.N

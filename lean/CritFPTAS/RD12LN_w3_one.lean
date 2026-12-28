import CritFPTAS.RD12LDefs

/-!
# RD12 node `w3_one`: proof (`RD12LN_w3_one`, sorry-free)

Frozen statement: `RD12LNodes.lean` (`CritFPTAS.RD12L.N.w3_one`); design log `reports/RD12-design.md` §4.
-/

namespace CritFPTAS.RD12L.N

open Finset CritFPTAS.Probe2A6A4

/-- N-W3ONE proof: `K/η⁵ ≥ 1` and `max 1 X ≥ 1` (`words.md:27`). -/
theorem w3_one_proof : W3CWGeOneStmt := by
  intro K ηW Ko Kst Krun hK hη hη1
  unfold w3CW
  have h5 : ηW ^ 5 ≤ 1 := pow_le_one₀ hη.le hη1
  have h5p : 0 < ηW ^ 5 := by positivity
  have h1 : 1 ≤ K / ηW ^ 5 := by rw [le_div_iff₀ h5p]; nlinarith
  have h2 : 1 ≤ max 1 (Ko * Kst ^ 2 * Krun ^ 4) := le_max_left _ _
  nlinarith

end CritFPTAS.RD12L.N

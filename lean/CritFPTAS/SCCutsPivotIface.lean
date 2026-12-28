import CritFPTAS.SCCutsPivotDefs
import CritFPTAS.SCCutsP2Defs

/-!
# CUTS-PIVOT: reconciliation of the CUTS-P2 interface (sorry-free)

The INTERFACE-PENDING hypothesis `P2FStmt d` (`SCCutsPivotDefs.lean:108`) follows from the frozen
CUTS-P2 export `SCCutsP2.P2FFullPCStmt d` (`SCCutsP2Defs.lean:220`, file sha256
`05a704f027e8cb42d6c4ffeb9bc95f6f234224a524da6aa6652c85e019dfbb50`). At integration,
`p22_word hd (p2F_of_cutsp2 H)` with `H` from `SCCutsP2.p2_f_full_pc`.
-/

namespace CritFPTAS.SCCutsPivot

/-- `(P2)` reconciliation (`proof/cuts.md:12–22`): the frozen `P2FFullPCStmt` implies `P2FStmt`. -/
theorem p2F_of_cutsp2 {d : ℕ} (H : SCCutsP2.P2FFullPCStmt d) : P2FStmt d := by
  intro K C₁ m₀ _
  obtain ⟨Z, c, C, hZ, hc, hC, H'⟩ := H K C₁ m₀
  exact ⟨Z, c, C, hZ, hc, hC, fun V _ _ G _ hdeg P _ _ ι _ _ a x Vi T h1 h2 h3 h4 h5 h6 =>
    H' V G hdeg P a x Vi T h1 h2 h3 h4 h5 h6⟩

end CritFPTAS.SCCutsPivot

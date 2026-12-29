import CritFPTAS.SCCutsPivotDefs
import CritFPTAS.SCCutsP2Defs

/-!
# GLUE-A, CUTS-PIVOT consumer: the (P2)_F adapter T2 (fully proved)

Composition task GLUE-A (`reports/COMPOSITION-PLAN.md` §3, `reports/INTERFACES.md` §4 T2; scratch
`comp/Comp1.lean` C5). Imports the frozen, fully proved Defs modules `SCCutsPivotDefs` (frozen
`cutspivot`, not yet in the root) and `SCCutsP2Defs` (in the root since `b52ea96`). **Defs-ready**; it
can enter the root together with `SCCutsPivotDefs`. No hypotheses besides the theorem's own premise.

CUTS-P2's export `SCCutsP2.P2FFullPCStmt d` (`SCCutsP2Defs.lean:220`) is stronger than CUTS-PIVOT's
pending `SCCutsPivot.P2FStmt d` (`SCCutsPivotDefs.lean:108`): it has no `1 ≤ K` premise, no
`IsSimplePath`/`P ≠ []` premises, and no `DecidableEq ι`; the adapter drops those premises. At
integration: `H_P2 := GlueA.p2fStmt_of_p2FFullPC d (SCCutsP2.p2_f_full_pc …)`.
-/

namespace CritFPTAS.GlueA

/-- **T2**: CUTS-P2 `P2FFullPCStmt` (`SCCutsP2Defs.lean:220`) implies CUTS-PIVOT's `P2FStmt`
(`SCCutsPivotDefs.lean:108`). -/
theorem p2fStmt_of_p2FFullPC (d : ℕ) (h : SCCutsP2.P2FFullPCStmt d) : SCCutsPivot.P2FStmt d := by
  intro K C₁ m₀ _hK
  obtain ⟨Z, c, C, hZ, hc, hC, H⟩ := h K C₁ m₀
  refine ⟨Z, c, C, hZ, hc, hC, ?_⟩
  intro V _ _ G _ hdeg P _hP _hne ι _ _ a x Vi T h1 h2 h3 h4 h5 h6
  exact H V G hdeg P a x Vi T h1 h2 h3 h4 h5 h6

end CritFPTAS.GlueA

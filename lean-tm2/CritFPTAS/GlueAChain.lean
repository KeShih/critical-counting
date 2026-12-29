import CritFPTAS.SCChainDefs
import CritFPTAS.SCCutsPivotDefs
import CritFPTAS.SCSparseEmitDefs

/-!
# GLUE-A, SC-CHAIN consumer: definitional bridges T8/C2, C3 (fully proved)

Composition task GLUE-A (`reports/COMPOSITION-PLAN.md` §3, `reports/INTERFACES.md` §4 T8; scratch
`comp/Comp1.lean` C2, C3). Imports the frozen, fully proved Defs modules `SCChainDefs` (frozen
`scchain`), `SCCutsPivotDefs` (frozen `cutspivot`) and `SCSparseEmitDefs` (frozen `sparseemit`); none
is in the root yet. **Defs-ready**; it can enter the root together with those three Defs modules.
No hypotheses remain.

At integration SC-CHAIN's `H_P22` and `H_saz` are closed by `exact` with the producers
`SCCutsPivot.p22_word hd H_P2` and `SCSparseEmit.statChain_azuma …`; these equalities record that
the closure is definitional.
-/

namespace CritFPTAS.GlueA

/-- **T8/C2**: SC-CHAIN's `(P22)` copy (`SCChainDefs.lean:313`) is definitionally CUTS-PIVOT's
`P22WordStmt` (`SCCutsPivotDefs.lean:278`). -/
theorem p22Stmt_eq (d : ℕ) : SCChain.P22Stmt d = SCCutsPivot.P22WordStmt d := rfl

/-- **T8/C3**: SC-CHAIN's `StatAzumaHyp` copy (`SCChainDefs.lean:302`) is definitionally
SPARSE-EMIT's `StatAzumaStmt` (`SCSparseEmitDefs.lean:620`). -/
theorem statAzuma_eq (d : ℕ) : SCChain.StatAzumaHyp d = SCSparseEmit.StatAzumaStmt d := rfl

end CritFPTAS.GlueA

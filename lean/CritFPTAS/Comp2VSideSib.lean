import CritFPTAS.SCClkSibBasic
import CritFPTAS.SCClkSibN_class_max
import CritFPTAS.scclkrowsFinal
import CritFPTAS.scclksibN_sib_cycle
import CritFPTAS.scclksibN_root_fail_pot
import CritFPTAS.scclksibN_root_contact_pot
import CritFPTAS.scclksibN_sib_splice
import CritFPTAS.scclksibN_arm_far
import CritFPTAS.scclksibN_exportSib_glue
import CritFPTAS.scclksibN_c35_path
import CritFPTAS.scclksibN_c34_glue

/-!
# COMP-2 V side: (C3) and (C40, cost form) from the one open CLOCKS-SIB node [SIB-REST]

Task `comp2-vside` (`reports/COMP-2-VSIDE.md`). The CLOCKS-SIB assembly `scclksibFinal.lean:188–218` composes
its targets `c3`, `c40_cost` from eight proved nodes and the one open node `N.sib_rest`; it is not in the
root because of that `sorry`. This module repeats the frozen composition (same lemmas, same order) with
the open node replaced by an explicit hypothesis, typed by its frozen node conclusion:

* `H_rest : SCClkSib.SibRestNodeStmt d` (`SCClkSibDefs.lean:333`, frozen `scclksib`; owner CLOCKS-SIB,
  node [SIB-REST], `scclksibFinal.lean:78`). The frozen node also takes the five helper statements
  `RootFailPot`, `RootContactPot`, `SibSplice`, `SibCycle`, `ArmFar` as `may_assume` premises; all five
  are proved (imported node files), so the bare conclusion is the whole remaining content.

The six CLOCKS-ROWS inputs and `PotLeBall` are discharged by the root (`scclkrowsFinal`).
No other hypothesis.
-/

namespace CritFPTAS.Comp2

open SCClkSib

/-- `ExportSib` from the open node [SIB-REST] (`scclksibFinal.lean:188`, frozen composition). -/
theorem exportSib_of_sibRest {d : ℕ} (hd : 2 ≤ d) (H_rest : SCClkSib.SibRestNodeStmt d) :
    SCClkSib.ExportSibStmt d :=
  NP.exportSib_glue hd (SCClkRows.N.intW_sq_le_stmt hd) (SCClkRows.N.c11_stmt hd)
    (SCClkRows.N.c12_GT_stmt hd) SCClkRows.N.c12_act_stmt (SCClkRows.N.c12_approx_stmt hd)
    (SCClkRows.N.costNorm_pot_stmt hd) H_rest (SCClkSib.sib_cont hd)

/-- **(C3)** (`SCClkSib.C3Stmt`, `SCClkSibDefs.lean:282`) from [SIB-REST]; frozen proof of `SCClkSib.c3`. -/
theorem c3_of_sibRest {d : ℕ} (hd : 2 ≤ d) (H_rest : SCClkSib.SibRestNodeStmt d) :
    SCClkSib.C3Stmt d :=
  SCClkSib.c3_of_parts (exportSib_of_sibRest hd H_rest)
    (NP.c34_glue hd (SCClkSib.dgt_le hd) (NP.c35_path hd) (NP.class_max hd) SCClkSib.amgm_preMax)

/-- **(C40), cost form** (`SCClkSib.C40CostStmt`, `SCClkSibDefs.lean:266`) from [SIB-REST]; frozen proof of
`SCClkSib.c40_cost` with `PotLeBall` from the root (`SCClkRows.N.potLe_ball`). -/
theorem c40cost_of_sibRest {d : ℕ} (hd : 2 ≤ d) (H_rest : SCClkSib.SibRestNodeStmt d) :
    SCClkSib.C40CostStmt d :=
  SCClkSib.c40cost_of_c40 (SCClkRows.N.costNorm_pot_stmt hd)
    (SCClkSib.c40_of_exportSib hd (fun r => SCClkRows.N.potLe_ball hd r)
      (exportSib_of_sibRest hd H_rest))

end CritFPTAS.Comp2

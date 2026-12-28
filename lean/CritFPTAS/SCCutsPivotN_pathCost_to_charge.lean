import CritFPTAS.SCCutsPivotDefs
import CritFPTAS.SCCutsULN_pathCost_to_charge

/-!
# CUTS-PIVOT node 9 `pathCost_to_charge` (proved by reuse)

`PathCostToChargeStmt d` is `SCCutsUL.PathCostToChargeStmt d` (`SCCutsULDefs.lean:393`) up to the
definitionally equal copies `indGS`, `liftPath`, `instDecidableRelIndGS`; it is discharged by the
sorry-free CUTS-UL proof. Review log: `reports/CUTSPIVOT-design.md` (independent review 2026-12-25).
-/

namespace CritFPTAS.SCCutsPivot.N

/-- Node 9 (`proof/cuts.md:277`), by reuse of `SCCutsULN_pathCost_to_charge.lean:121`. -/
theorem pathCost_to_charge_proof {d : ℕ} (hd : 2 ≤ d) : PathCostToChargeStmt d :=
  CritFPTAS.SCCutsUL.N.pathCost_to_charge_proof hd

end CritFPTAS.SCCutsPivot.N

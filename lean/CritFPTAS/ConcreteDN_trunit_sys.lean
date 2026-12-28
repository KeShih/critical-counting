import CritFPTAS.ConcreteDN_tunit_sys

/-! # ConcreteD node proof: `trunit_sys` (`levels.md:242`) -/

namespace CritFPTAS.ConcreteD.N

/-- The row forecasts are probabilities (SC-LEVELS `rowT` is a `fcCut`). -/
theorem trunit_sys_proof {d : ℕ} (hd : 2 ≤ d) : TrUnitSysStmt d := by
  intro V _ _ G _ v N Cm Cp M Nst src i r σ
  exact fcCut_mem01 G hd _ _ _

end CritFPTAS.ConcreteD.N

import CritFPTAS.ConcreteDDefs

/-! # ConcreteD node proof: `gapspos_sys` (`projection.md:66`) -/

namespace CritFPTAS.ConcreteD.N

/-- The stop distances are positive. -/
theorem gapspos_sys_proof {d : ℕ} : GapsPosSysStmt d := by
  intro V _ _ G _ v N Cm Cp M Nst src i g hg
  exact (Finset.mem_filter.1 hg).2

end CritFPTAS.ConcreteD.N

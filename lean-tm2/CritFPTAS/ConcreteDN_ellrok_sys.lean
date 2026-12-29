import CritFPTAS.ConcreteDDefs

/-! # ConcreteD node proof: `ellrok_sys` (`levels.md:242`) -/

namespace CritFPTAS.ConcreteD.N

/-- `ℓ_i ≤ R_i`. -/
theorem ellrok_sys_proof {d : ℕ} : EllROKSysStmt d := by
  intro V _ _ G _ v N Cm Cp M Nst src i σ
  exact min_le_right _ _

end CritFPTAS.ConcreteD.N

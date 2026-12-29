import CritFPTAS.ConcreteDDefs

/-! # ConcreteD node proof: `ellok_sys` (`stops.md:19`; WB-stops F3) -/

namespace CritFPTAS.ConcreteD.N

/-- The clamped levels lie in `[min(N_g, R_i), R_i]`. -/
theorem ellok_sys_proof {d : ℕ} : EllOKSysStmt d := by
  intro V _ _ G _ v N Cm Cp M Nst src i g σ
  exact ⟨le_max_left _ _, max_le (min_le_right _ _) (min_le_right _ _)⟩

end CritFPTAS.ConcreteD.N

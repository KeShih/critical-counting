import CritFPTAS.ConcreteBDefs
import CritFPTAS.SCB25Final

/-! Proof of node `m4_of_env` (`ConcreteBNodes.lean`). -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-- M4: a marked-list system with `m4Weight` weights gives `M4CountIface` (`ties.md:66–70`; `SCB25.m4CountIface_of_stmt`). -/
theorem m4_of_env_proof (hM4 : SCTies.M4CountStmt) (k : SrcConst) (hk : k.Ok) {d m t : ℕ}
    (MD : DecModel d m t) (h : M4Env MD k) : M4CountIface MD.T MD.wL := by
  obtain ⟨WordInst, Desc, _, M, hT, hw, hdeg, hcnt⟩ := h
  obtain ⟨-, -, -, -, -, -, hε, hCε, hCm, -⟩ := hk
  rw [hT, hw]
  exact SCB25.m4CountIface_of_stmt hM4 hε hCε hCm M hdeg hcnt

end CritFPTAS.ConcreteB

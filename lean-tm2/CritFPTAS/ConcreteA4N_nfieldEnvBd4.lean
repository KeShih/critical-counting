import CritFPTAS.ConcreteA4Defs
import CritFPTAS.ConcreteALib

/-! # ConcreteA v4 node N4-ENV (proof; design log `reports/CONCRETEA4-design.md`; v3 proof at RD4 v4's model) -/

namespace CritFPTAS.ConcreteA4

open CritFPTAS.SC.Phi CritFPTAS.ConcreteA

/-- N4-ENV: envelopes in `[0, Wmax]` by the clip (`readout.md:45`; `AHRDv2Model.lean:238`). -/
theorem nfieldEnvBd4_proof : NFieldEnvBd4 := by
  intro V _ _ d m C M20 P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 w η s' m'
  exact wenvN_mem (le_max_left 0 C.Wmax) _ _ _ _ _

end CritFPTAS.ConcreteA4

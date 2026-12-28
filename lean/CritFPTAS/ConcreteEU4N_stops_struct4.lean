import CritFPTAS.ConcreteEU4Defs
import CritFPTAS.ConcreteDN_tunit_sys
import CritFPTAS.ConcreteDN_trunit_sys
import CritFPTAS.ConcreteDN_obscard_sys
import CritFPTAS.ConcreteDN_ellok_sys
import CritFPTAS.ConcreteDN_ellrok_sys
import CritFPTAS.ConcreteDN_gapspos_sys
import CritFPTAS.ConcreteDN_meas_sys

/-! # ConcreteEU4 node proof: `stops_struct4` (reuses the 7 sorry-free v3 `ConcreteDN_*_sys` proofs) -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteEU4.N

open CritFPTAS.ConcreteEU4
open CritFPTAS.ConcreteD (datOf bbOf)

/-- **Node 1 (`stops_struct4`)**: discharges `TUnit`, `TrUnit`, `ObsCard`, `EllOK`, `EllROK`, `GapsPos`
and `StopsMeas` for `SyOf` (`ConcreteD.StopsRed d`; verbatim reuse of the 7 v3 `ConcreteDN_*_sys` proofs). -/
theorem stops_struct4_proof {d : ℕ} : StopsStruct4Stmt d := by
  intro c hc hthr κU Cm Cp V _ _ P t K hK X hℓ Zfam A20 src hsrc
  have hd : 2 ≤ d := hc.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun w hw τ a => ?_, ConcreteD.N.meas_sys_proof c κU Cm Cp P t K hK X Zfam src⟩
  obtain ⟨⟨hU6In, hK5, hJ⟩, ⟨hZ10, hZ2, hExt⟩, ⟨hSp, hMb, hOff⟩, ⟨hF, hN15o, hRho, hN9, hN15p, hN17⟩⟩ :=
    hsrc w hw τ a
  have hT := ConcreteD.N.tunit_sys_proof hd P.GS (bbOf P w) t Cm Cp c.M c.Nst (src w (datOf P K X τ) a)
  have hTr := ConcreteD.N.trunit_sys_proof hd P.GS (bbOf P w) t Cm Cp c.M c.Nst (src w (datOf P K X τ) a)
  have hObs := ConcreteD.N.obscard_sys_proof hd P.GS (bbOf P w) t Cm Cp c.M c.Nst
    (src w (datOf P K X τ) a) c.Cobs c.Cg hthr.1 hthr.2
  have hEll := ConcreteD.N.ellok_sys_proof P.GS (bbOf P w) t Cm Cp c.M c.Nst (src w (datOf P K X τ) a)
  have hEllR := ConcreteD.N.ellrok_sys_proof P.GS (bbOf P w) t Cm Cp c.M c.Nst (src w (datOf P K X τ) a)
  have hGap := ConcreteD.N.gapspos_sys_proof P.GS (bbOf P w) t Cm Cp c.M c.Nst (src w (datOf P K X τ) a)
  exact ⟨hU6In, fun k => ⟨hT, hObs, hF k, hN15o k⟩,
    fun k => ⟨hK5, hEll, hT, hJ, hRho k, hN9 k, hN15p k, hGap⟩, ⟨hZ10, hEllR, hTr, hSp, hMb, hOff⟩,
    ⟨hN17, hZ2, hExt⟩⟩

end CritFPTAS.ConcreteEU4.N

import CritFPTAS.ConcreteA4Defs

/-! # ConcreteA v4 node N4-BSL (proof; design log `reports/CONCRETEA4-design.md`; v3 proof at RD4 v4's model) -/

namespace CritFPTAS.ConcreteA4

open CritFPTAS.SC.Phi CritFPTAS.ConcreteA

/-- N4-BSL: slot values bounded by `Bmax` by the gate (`readout.md:72`; `AHRDv2Model.lean:241`). -/
theorem nfieldBslBd4_proof : NFieldBslBd4 := by
  classical
  intro V _ _ d m C M20 P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 w η j x
  show ‖(nfVals2 C M20 Vl.base).BslP _ _ x‖ ≤ C.BmaxN
  simp only [nfVals2]
  split_ifs with h
  · exact h.2 _
  · rw [norm_zero]
    exact le_max_left 0 C.Bmax

end CritFPTAS.ConcreteA4

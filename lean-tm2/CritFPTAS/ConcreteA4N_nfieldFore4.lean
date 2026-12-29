import CritFPTAS.ConcreteA4Defs
import CritFPTAS.ConcreteAN_nfieldFore

/-! # ConcreteA v4 node N4-FORE (proof; design log `reports/CONCRETEA4-design.md`; the v3 proof at RD4 v4's
model, reusing `foreN_bd`, `toNKind_P`, `toNKind_O` of `ConcreteAN_nfieldFore.lean`) -/

namespace CritFPTAS.ConcreteA4

open CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ConcreteA

/-- N4-FORE: the `fore` bound of `RDHyps2` by the forecast gate (`readout.md:45`; `AHRDv2Model.lean:233`). -/
theorem nfieldFore4_proof : NFieldFore4 := by
  classical
  intro V _ _ d m C M20 P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 w η n a ha
  obtain ⟨hst, hlen, -, -⟩ := RD4L.schedIv_data ha
  have hb := foreN_bd C M20 Vl.base (Hid2.drop K (nfX X).toV2 η.1) (Vals2.slotAll w) n.1
  refine ⟨fun hP => ?_, fun hO => ?_⟩
  · have := hb.1 (toNKind_P hP)
    rw [hst, hlen]
    exact this
  · have := hb.2 (toNKind_O hO)
    rw [hst, hlen]
    exact this

end CritFPTAS.ConcreteA4

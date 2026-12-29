import CritFPTAS.CA1V2_P22K_TransitMaps
import CritFPTAS.CA1V2_P22K_TransitJet
import CritFPTAS.CA1V2_P22K_TransitHist
import CritFPTAS.CA1V2_P22K_TransitWires
import CritFPTAS.CA1V2_P22K_TransitPad
import CritFPTAS.CA1V2_P22K_TransitCorr
import CritFPTAS.CA1V2_P22K_TransitObs
import CritFPTAS.CA1V2_P22K_A1_3t_cx_Repair

/-! # P22K. Landing of all supported positive reports (packets.md:106–123) -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem positive_proof : CX.Restricted.Positive := by
  intro d m hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv _ _ q hq _ _ hver hsign
  refine combine hx (histories_proof hd Q ε h p x) (wires_proof hd Q ε h p x)
    (valid_proof hd Q ε h p x) (corrections_proof hd Q ε h p x)
    (observations_proof hd Q ε h p x) hv hw hp q hq hver hsign ?_
  intro σ r P c hpl I hi J hj R
  obtain ⟨ht,he,_⟩ := jet_proof (hd := hd) (Q := Q) (h := h) hx P hpl hi hj R
  exact ⟨ht,he⟩

#print axioms positive_proof
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end

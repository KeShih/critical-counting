import CritFPTAS.CA1V2_P22K_TransitObsCore
import CritFPTAS.CA1V2_P22K_TransitChange
import CritFPTAS.CA1V2_P22K_TransitSupport
import CritFPTAS.CA1V2_P22K_TransitSign
import CritFPTAS.CA1V2_P7_Phases

/-! # P22. Observation transport for the retimed occurrence -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem observations_proof {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) : Observations hd Q ε h p x := by
  intro hx v w σ q P c hc hm _
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact P.record_view hx.1 hg hm P.sign_pad
    (fun _ hI _ hJ hIJ => P.support_transport hx.1 hg hI hIJ hc hJ)
    (fun _ hI _ _ hIJ => P.change_transport hx.1 hg (P7.delta_le hd Q ε h) hI hIJ)

#print axioms observations_proof
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end

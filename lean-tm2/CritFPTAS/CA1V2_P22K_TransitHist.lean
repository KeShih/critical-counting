import CritFPTAS.CA1V2_P22K_TransitHistGeometry
import CritFPTAS.CA1V2_P22K_TransitHistInj
import CritFPTAS.CA1V2_P22K_TransitStart
import CritFPTAS.CA1V2_P22K_TransitSingle
import CritFPTAS.CA1V2_P22K_TransitRestriction
import CritFPTAS.CA1V2_P22K_TransitFree

/-! P22, retiming occurrence histories including their grouped D3 indices. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem histories_proof {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) : Histories hd Q ε h p x := by
  refine Run.histories_of_parts hd Q ε h p x (Run.recover_deck hd Q ε h p x)
    (Run.joinTwo hd Q ε h p x) (Run.projectOne hd Q ε h p x)
    (Run.setup hd Q ε h p x) (Run.simulate hd Q ε h p x) ?_ ?_
  · intro hr hg v w B C k i j e hc hb hw hs
    exact Run.shifted hd Q hr hg i j e hc hb hw hs
  · intro hr hg v w B i j hj rev k z hB hc hi hcl hk
    exact Run.single_free_group hd hr hg i j hj rev k z hB hc hi hcl hk

#print axioms histories_proof
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end

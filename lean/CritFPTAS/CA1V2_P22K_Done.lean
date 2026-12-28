import CritFPTAS.CA1V2_P22K_TransitPositive
import CritFPTAS.CA1V2_P22K_A2_1_cx
import CritFPTAS.CA1V2_P22K_BDone

/-! Register exchange for the original readout. The forward injection only
needs clocks with a supported negative correction set. -/
namespace CritFPTAS.CA1V2J.P22.K
open AH AH.N ReadoutAsm CA2 SC.Phi RD14L

theorem registers_done :
    ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        let D := make hd Q ε h p x
        Exchange D (middle D (aux hd Q ε h p x)) (readSum D) :=
  A1.P2.CX.Restricted.registers_of_positive A1.P2.Transit.positive_proof
    A2.pieceA2_proof pieceB_proof

end CritFPTAS.CA1V2J.P22.K

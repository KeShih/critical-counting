import CritFPTAS.CA1V2_Asm_Pieces2
import CritFPTAS.CA1V2_P7K_S1_1dG9_agy
import CritFPTAS.CA1V2_P22K_I

/-!
# Assembly after agy's (G9) proof and the P22 sub-interface (coordinator code)

`headline_of_pieces2` with `Piece1dG9` discharged by agy's `P7K.piece1dG9_proof_agy`
(so Step 1 is fully proved) and `h_registers` replaced by the four frozen P22 pieces
through `P22.K.registers_of_pieces` (CA1V2_P22K_I.lean).
-/

namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

theorem headline_of_pieces3
    (h4a : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.UncoveredPhysSupport hd Q ε h p x)
    (h4c : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.LocalityRows hd Q ε h p x)
    (h4d : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.HeatBathCentering hd Q ε h p x)
    (h6g : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.K10Assembly hd Q ε h p x)
    (h_kbd : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        let 𝓜 := (make hd Q ε h p x).kit.model
        let K := (plan hd Q ε h).K
        SCB25.KBDBody hd x.P Q 𝓜.base.phiAt K.ρu K.ν K.rv K.CB x.n x.T)
    (hA : P22.K.PieceA1a) (hF : P22.K.PieceA1b) (hS : P22.K.PieceA2) (hB : P22.K.PieceB) :
    MilestoneAHeadline κA MilestoneAAsm.pureFixed MilestoneAAsm.mirrorFixed :=
  headline_of_pieces2
    (fun hd Q ε h p x => P7K.piece1dG9_proof_agy (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    h4a h4c h4d h6g h_kbd (P22.K.registers_of_pieces hA hF hS hB)

end CritFPTAS.CA1V2J.Asm

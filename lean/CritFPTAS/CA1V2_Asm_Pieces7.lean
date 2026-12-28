import CritFPTAS.CA1V2_Asm_Pieces6
import CritFPTAS.CA1V2_P7K_S6_g_1_cx
import CritFPTAS.CA1V2_P22K_FacReplay_cx
import CritFPTAS.CA1V2_P22K_FacRows_cx

/-!
# Assembly after Codex's 6g1, FacReplay, FacRows (coordinator code)

`headline_of_pieces6` with 6g1 (`disint_proof_cx`), FacReplay (`facReplay_proof_cx`) and FacRows
(`facRows_proof_cx`) discharged.  Note: Codex reports `A1_3t` refuted modulo a `SwapWitness`
(two-row matrix cycle whose parity is selected by time order); under investigation.
-/

namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

theorem headline_of_pieces7
    (h6g2 : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.G.GroupExpansion hd Q ε h p x)
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ P16.altAgyR2.tubeR2 hd ε h (P16.altOpusPI.C_PI hd ε h) (P16.altAgyR2.G_R2 hd ε))
    (h1a : P16.P16K.P1a) (h1b : P16.P16K.P1b) (h2 : P16.P16K.P2) (h3a : P16.P16K.P3a)
    (h3b : P16.P16K.P3b) (h4 : P16.P16K.P4)
    (h3t : P22.K.A1.P2.A1_3t)
    (h21 : P22.K.A2.A2_1) (hb1 : P22.K.A22.A2_2b1) (hb2 : P22.K.A22.A2_2b2)
    (hB1 : P22.K.B2.PieceB1) (hRows : P22.K.B2.PieceRows) :
    MilestoneAHeadline κA MilestoneAAsm.pureFixed MilestoneAAsm.mirrorFixed :=
  headline_of_pieces6 (fun hd Q ε h p x => P7K.S6.G.disint_proof_cx hd Q ε h p x) h6g2 hT2
    h1a h1b h2 h3a h3b h4 P22.K.A1.P2.facReplay_proof_cx P22.K.A1.P2.facRows_proof_cx h3t
    h21 hb1 hb2 hB1 hRows

end CritFPTAS.CA1V2J.Asm

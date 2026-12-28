import CritFPTAS.CA1V2_Asm_Pieces5
import CritFPTAS.CA1V2_P7K_S6_g_3_cx
import CritFPTAS.CA1V2_P16K_I
import CritFPTAS.CA1V2_P22K_T
import CritFPTAS.CA1V2_P22K_A1_1_cx
import CritFPTAS.CA1V2_P22K_A1_2_Local
import CritFPTAS.CA1V2_P22K_A2_I
import CritFPTAS.CA1V2_P22K_A2_2_Reads
import CritFPTAS.CA1V2_P22K_B2_Final

/-!
# Assembly at the frozen second-level pieces (coordinator code)

Every remaining hypothesis is a frozen piece:
* P7: 6g1 `Disint`, 6g2 `GroupExpansion` (6g3 discharged by Codex's `incValues_proof_cx`);
* P16: (T2) (Revision 7, D0 tube) and the six pieces P1a, P1b, P2, P3a, P3b, P4 of
  `CA1V2_P16K_I.lean`, through `fineCoreInterior_of_pieces'` and `kbdGoal_of_T2_fineCore`;
* P22: the twin split of A1 (A1_1 discharged by Codex's `a1_1_proof_cx`; FacReplay, FacRows,
  A1_3t), A2 = A2_1 + (A2_2b1, A2_2b2), B = PieceB1 + PieceRows, through
  `registers_of_transplant`.
-/

namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

theorem headline_of_pieces6
    (h6g1 : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.G.Disint hd Q ε h p x)
    (h6g2 : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.G.GroupExpansion hd Q ε h p x)
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ P16.altAgyR2.tubeR2 hd ε h (P16.altOpusPI.C_PI hd ε h) (P16.altAgyR2.G_R2 hd ε))
    (h1a : P16.P16K.P1a) (h1b : P16.P16K.P1b) (h2 : P16.P16K.P2) (h3a : P16.P16K.P3a)
    (h3b : P16.P16K.P3b) (h4 : P16.P16K.P4)
    (hRep : P22.K.A1.P2.FacReplay) (hRow : P22.K.A1.P2.FacRows) (h3t : P22.K.A1.P2.A1_3t)
    (h21 : P22.K.A2.A2_1) (hb1 : P22.K.A22.A2_2b1) (hb2 : P22.K.A22.A2_2b2)
    (hB1 : P22.K.B2.PieceB1) (hRows : P22.K.B2.PieceRows) :
    MilestoneAHeadline κA MilestoneAAsm.pureFixed MilestoneAAsm.mirrorFixed :=
  headline_of_pieces2
    (fun hd Q ε h p x => P7K.piece1dG9_proof_agy (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    (fun hd Q ε h p x => P7K.S4.uncoveredPhysSupport_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    (fun hd Q ε h p x => P7K.S4.localityRows_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    (fun hd Q ε h p x => P7K.S4.heatBathCentering_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    (fun hd Q ε h p x => P7K.S6.G.k10Assembly_of_pieces (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x) (h6g1 hd Q ε h p x)
      (h6g2 hd Q ε h p x) (P7K.S6.G.incValues_proof_cx (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x)) (P7K.S6.G.roles_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
      (P7K.S6.G.protection_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x)) (P7K.S6.G.detCube_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x)))
    (P16.altCore.kbdGoal_of_T2_fineCore hT2
      (P16.P16K.fineCoreInterior_of_pieces' h1a h1b h2 h3a h3b h4))
    (P22.K.registers_of_transplant
      (P22.K.A1.P2.transplant_of_rest P22.K.A1.a1_1_proof_cx hRep hRow h3t)
      (P22.K.A2.selfFactor_of_pieces h21 (P22.K.A22.a2_2_of_split hb1 hb2))
      (P22.K.B2.pieceB_of_B1_rows hB1 hRows))

end CritFPTAS.CA1V2J.Asm

import CritFPTAS.CA1V2_Asm_Pieces7
import CritFPTAS.CA1V2_P7K_S6_g_2_cx

/-!
# P7 is proved (coordinator code)

`p7_agreement`: the P7 field `Each.agreement` of CA-1 v2, unconditionally, assembled from
`P7K.agreement_of_steps` and the proofs of all six steps:
* Step 1: pieces 1a, 1b, 1c, 1d (with agy's (G9) branch);
* Steps 2, 3, 5: `step2_proof`, `step3_proof`, `step5_proof`;
* Step 4: DemandTagged, 4a (Revision 6), 4b, 4c, 4d;
* Step 6: 6a–6f and 6g = `k10Assembly_of_pieces` with 6g1, 6g2, 6g3 (Codex) and 6g4–6g6.

`headline_of_pieces8`: `headline_of_pieces7` with 6g2 discharged (so no P7 hypothesis remains).
-/

namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

theorem p7_agreement {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x) :
    Agreement (make hd Q ε h p x) :=
  P7K.agreement_of_steps hd Q ε h p x hx
    (P7K.step1_of_pieces (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x)
      P7K.piece1a_proof
      (P7K.piece1b_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
      (P7K.piece1c_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
      (P7K.piece1d_of_G9 (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x)
        (P7K.piece1dG9_proof_agy (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))))
    (P7K.step2_proof hd Q ε h p x)
    (P7K.step3_proof hd Q ε h p x)
    (P7K.S4.step4_of_pieces (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x)
      (P7K.S4.demandTagged (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
      (P7K.S4.uncoveredPhysSupport_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
      (P7K.S4.localityTables_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
      (P7K.S4.localityRows_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
      (P7K.S4.heatBathCentering_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x)))
    (P7K.step5_proof hd Q ε h p x)
    (P7K.S6.step6_of_open (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x)
      (P7K.S6.menuProduct_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
      (P7K.S6.k3k8Slot_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
      (P7K.S6.G.k10Assembly_of_pieces (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x)
        (P7K.S6.G.disint_proof_cx hd Q ε h p x)
        (P7K.S6.G.groupExpansion_proof_cx (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
        (P7K.S6.G.incValues_proof_cx (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
        (P7K.S6.G.roles_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
        (P7K.S6.G.protection_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
        (P7K.S6.G.detCube_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))))

theorem headline_of_pieces8
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ P16.altAgyR2.tubeR2 hd ε h (P16.altOpusPI.C_PI hd ε h) (P16.altAgyR2.G_R2 hd ε))
    (h1a : P16.P16K.P1a) (h1b : P16.P16K.P1b) (h2 : P16.P16K.P2) (h3a : P16.P16K.P3a)
    (h3b : P16.P16K.P3b) (h4 : P16.P16K.P4)
    (h3t : P22.K.A1.P2.A1_3t)
    (h21 : P22.K.A2.A2_1) (hb1 : P22.K.A22.A2_2b1) (hb2 : P22.K.A22.A2_2b2)
    (hB1 : P22.K.B2.PieceB1) (hRows : P22.K.B2.PieceRows) :
    MilestoneAHeadline κA MilestoneAAsm.pureFixed MilestoneAAsm.mirrorFixed :=
  headline_of_pieces7
    (fun hd Q ε h p x => P7K.S6.G.groupExpansion_proof_cx (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    hT2 h1a h1b h2 h3a h3b h4 h3t h21 hb1 hb2 hB1 hRows

end CritFPTAS.CA1V2J.Asm

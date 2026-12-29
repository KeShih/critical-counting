import CritFPTAS.CA1V2_Asm_Pieces4
import CritFPTAS.CA1V2_P7K_S4_a2
import CritFPTAS.CA1V2_P7K_S4_c
import CritFPTAS.CA1V2_P7K_S4_dp
import CritFPTAS.CA1V2_P7K_S6_g_4
import CritFPTAS.CA1V2_P7K_S6_g_5
import CritFPTAS.CA1V2_P7K_S6_g_6

/-!
# Assembly after Revisions 5 and 6 (coordinator code)

`headline_of_pieces4` with Step 4 of P7 fully discharged (4a `uncoveredPhysSupport_proof` at the
Revision 6 definitions, 4c `localityRows_proof`, 4d `heatBathCentering_proof`) and piece 6g reduced
by `P7K.S6.G.k10Assembly_of_pieces` to 6g1 `Disint`, 6g2 `GroupExpansion`, 6g3 `IncValues`
(6g4 `roles_proof`, 6g5 `protection_proof`, 6g6 `detCube_proof` proved).  Revision 5 discharged the
shifted (N18) count, so no `h_shiftedN18` remains.
-/

namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

theorem headline_of_pieces5
    (h6g1 : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.G.Disint hd Q ε h p x)
    (h6g2 : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.G.GroupExpansion hd Q ε h p x)
    (h6g3 : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.G.IncValues hd Q ε h p x)
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ P16.altAgyR2.tubeR2 hd ε h (P16.altOpusPI.C_PI hd ε h) (P16.altAgyR2.G_R2 hd ε))
    (hFine : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        P16.altCore.FineCoreInterior hd Q ε h p x (P16.altOpusPI.C_PI hd ε h))
    (hA : P22.K.PieceA1a) (hF : P22.K.PieceA1b) (hS : P22.K.PieceA2) (hB : P22.K.PieceB) :
    MilestoneAHeadline κA MilestoneAAsm.pureFixed MilestoneAAsm.mirrorFixed :=
  headline_of_pieces4
    (fun hd Q ε h p x => P7K.S4.uncoveredPhysSupport_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    (fun hd Q ε h p x => P7K.S4.localityRows_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    (fun hd Q ε h p x => P7K.S4.heatBathCentering_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    (fun hd Q ε h p x => P7K.S6.G.k10Assembly_of_pieces (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x) (h6g1 hd Q ε h p x)
      (h6g2 hd Q ε h p x) (h6g3 hd Q ε h p x) (P7K.S6.G.roles_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
      (P7K.S6.G.protection_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x)) (P7K.S6.G.detCube_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x)))
    hT2 hFine hA hF hS hB

end CritFPTAS.CA1V2J.Asm

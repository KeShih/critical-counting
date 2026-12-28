import CritFPTAS.CA1V2_Asm_P7K3
import CritFPTAS.CA1V2_P7K_S1_1b
import CritFPTAS.CA1V2_P7K_S1_1c
import CritFPTAS.CA1V2_P7K_S1_1d
import CritFPTAS.CA1V2_P7K_S4_b
import CritFPTAS.CA1V2_P7K_S6_b
import CritFPTAS.CA1V2_P7K_S6_f

/-!
# Assembly after the second P7K round (coordinator code)

`headline_of_pieces_p25` with pieces 1b, 1c (proved), 1d reduced to its (G9) branch
(`piece1d_of_G9`), 4b, 6b, 6f (proved).  Remaining hypotheses: `Piece1dG9`, 4a
(`UncoveredPhysSupport`, false at the current definitions; Revision 6), 4c, 4d, 6g, and the
node goals kbd (P16), registers (P22), shifted N18 (P19).
-/

namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

theorem headline_of_pieces2
    (h1dG9 : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.Piece1dG9 hd Q ε h p x)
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
    (h_registers : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        let D := make hd Q ε h p x
        Exchange D (middle D (aux hd Q ε h p x)) (readSum D)) :
    MilestoneAHeadline κA MilestoneAAsm.pureFixed MilestoneAAsm.mirrorFixed :=
  headline_of_pieces_p25
    (fun hd Q ε h p x => P7K.piece1b_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    (fun hd Q ε h p x => P7K.piece1c_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    (fun hd Q ε h p x => P7K.piece1d_of_G9 (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x) (h1dG9 hd Q ε h p x))
    h4a
    (fun hd Q ε h p x => P7K.S4.localityTables_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    h4c h4d
    (fun hd Q ε h p x => P7K.S6.menuProduct_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    (fun hd Q ε h p x => P7K.S6.k3k8Slot_proof (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
    h6g h_kbd h_registers

end CritFPTAS.CA1V2J.Asm

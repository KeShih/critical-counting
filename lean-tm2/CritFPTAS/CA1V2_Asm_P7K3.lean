import CritFPTAS.CA1V2_Asm_P7K2
import CritFPTAS.CA1V2_P25_alt_agy

/-!
# Assembly with P25 discharged (coordinator code)

`headline_of_pieces` with `h_normQ` discharged by agy's `P25.altAgy.out.normQ_proof`
(CA1V2_P25_alt_agy.lean, Revision 5).
-/

namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

theorem headline_of_pieces_p25
    (h1b : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.Piece1b hd Q ε h p x)
    (h1c : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.Piece1c hd Q ε h p x)
    (h1d : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.Piece1d hd Q ε h p x)
    (h4a : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.UncoveredPhysSupport hd Q ε h p x)
    (h4b : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.LocalityTables hd Q ε h p x)
    (h4c : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.LocalityRows hd Q ε h p x)
    (h4d : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.HeatBathCentering hd Q ε h p x)
    (h6b : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.MenuProduct hd Q ε h p x)
    (h6f : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.K3K8Slot hd Q ε h p x)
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
  headline_of_pieces h1b h1c h1d h4a h4b h4c h4d h6b h6f h6g h_kbd h_registers
    (fun hd Q ε h p x hx => P25.altAgy.out.normQ_proof hd Q ε h p x hx)

end CritFPTAS.CA1V2J.Asm

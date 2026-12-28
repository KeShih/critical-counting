import CritFPTAS.CA1V2_Asm_Pieces3
import CritFPTAS.CA1V2_P16_core

/-!
# Assembly with P16 retargeted to the component-level interior (coordinator code)

`headline_of_pieces3` with `h_kbd` replaced by (T2) (the D0 tube inequality of
reports/P16-T1T2-proposal.md, to be made true by Revision 7) and
`P16.altCore.FineCoreInterior C_PI` (reports/P16K-plan.md), through
`P16.altCore.kbdGoal_of_T2_fineCore`.  The earlier interior `CoreInterior` is false in general
(reports/P16-core-report.md §2).
-/

namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

theorem headline_of_pieces4
    (h4a : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.UncoveredPhysSupport hd Q ε h p x)
    (h4c : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.LocalityRows hd Q ε h p x)
    (h4d : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.HeatBathCentering hd Q ε h p x)
    (h6g : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.K10Assembly hd Q ε h p x)
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ P16.altAgyR2.tubeR2 hd ε h (P16.altOpusPI.C_PI hd ε h) (P16.altAgyR2.G_R2 hd ε))
    (hFine : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        P16.altCore.FineCoreInterior hd Q ε h p x (P16.altOpusPI.C_PI hd ε h))
    (hA : P22.K.PieceA1a) (hF : P22.K.PieceA1b) (hS : P22.K.PieceA2) (hB : P22.K.PieceB) :
    MilestoneAHeadline κA MilestoneAAsm.pureFixed MilestoneAAsm.mirrorFixed :=
  headline_of_pieces3 h4a h4c h4d h6g (P16.altCore.kbdGoal_of_T2_fineCore hT2 hFine)
    hA hF hS hB

end CritFPTAS.CA1V2J.Asm

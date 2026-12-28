import CritFPTAS.CA1V2_Asm_P7Done
import CritFPTAS.CA1V2_P16K3_I
import CritFPTAS.CA1V2_P22K_Done

/-! Assemble the fixed headline using the register exchange theorem. -/
namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

theorem headline_of_kbd (hk : P16.KbdGoal) :
    MilestoneAHeadline κA MilestoneAAsm.pureFixed MilestoneAAsm.mirrorFixed :=
  headline_of
    (fun hd Q ε h p x hx => p7_agreement hd Q ε h p x hx)
    hk
    P22.K.registers_done
    (fun hd Q ε h p x hx => P25.altAgy.out.normQ_proof hd Q ε h p x hx)

theorem headline_of_norm
    (hn : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        P16.P16K3.NormCoreInterior hd Q ε h p x) :
    MilestoneAHeadline κA MilestoneAAsm.pureFixed MilestoneAAsm.mirrorFixed :=
  headline_of_kbd (P16.P16K3.kbdGoal_of_normCore hn)

end CritFPTAS.CA1V2J.Asm

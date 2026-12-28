import CritFPTAS.CA1V2_Asm_Norm
import CritFPTAS.CA1V2_P16K3_KbdDone

/-! Milestone A with the fixed two implementations. -/
namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

theorem headline :
    MilestoneAHeadline κA MilestoneAAsm.pureFixed MilestoneAAsm.mirrorFixed :=
  headline_of_kbd P16.P16K3.kbd_done

end CritFPTAS.CA1V2J.Asm

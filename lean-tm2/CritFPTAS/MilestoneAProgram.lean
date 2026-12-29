import CritFPTAS.MSARunDefs

namespace CritFPTAS.MilestoneAAsm
open MSA MSA.FPTASInputQ

/-- The fixed pure core and its mirror at degree `Δ` (`d = Δ - 1`). -/
def pureFixed (Δ : ℕ) (K : κA Δ) : FPTASInput → ℚ := coreOf (MSARun.kitQ (Δ - 1)).tabQ K

end CritFPTAS.MilestoneAAsm

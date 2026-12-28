import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `tilt_of_n18` (W-D §3.4 step 3). -/
theorem tilt_of_n18_proof {d : ℕ} (h : N18WeightedStmt) : TiltStmt d := by
  intro V _ _ P t Zw C18 Sp St _ μ ES R hC18 hZw hμ hN18 w hw τ ν hν
  have hkl : 0 ≤ SCProb.kl ν (μ τ) :=
    SCProb.kl_nonneg_of_le ν (μ τ) hν.1 (hμ.1 τ) hν.2.2 (le_of_eq (by rw [hμ.2 τ, hν.2.1]))
  have hA : 0 ≤ SCProb.kl ν (μ τ) + (Zw w + Probe2A5.biasBare P w) := by
    have := Probe2A5.biasBare_nonneg P w; have := hZw w; linarith
  exact h ν (fun r σ => (evCnt (ES w σ τ) r : ℝ)) C18 _ R hν.1 hC18 hA
    (fun r => hN18 w hw τ ν hν r)

end CritFPTAS.RD14L.N

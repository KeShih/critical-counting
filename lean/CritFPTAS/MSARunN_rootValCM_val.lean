import CritFPTAS.MSARunDefs
import CritFPTAS.LOPercLemmas

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (sumF_val)

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- RUN-M V11 computes the scalar output of `CompCDefs.lean:350`. -/
theorem rootValCM_val_proof (m : MixRepT V d) (τ η : ℚ) :
    (rootValCM (CompC.mixQ m τ).u (CompC.mixQ m τ).v η).val = CompC.rootVal (CompC.mixQ m τ) η := by
  have hc : (c0M η).val = CompC.c0 η := by
    by_cases h : 1 ≤ ⌈η⁻¹⌉₊ <;> simp [c0M, divQ, ceilQ, leN, one_div, CompC.c0, max_def, h]
  simp only [rootValCM, kap0M, nOutM, val_bind, hc, sumF_val, LOPerc.minQM_val,
    LOPerc.maxQM_val, CompC.rootVal, min_def_lt, max_def_lt]
  rfl

end CritFPTAS.MSARun

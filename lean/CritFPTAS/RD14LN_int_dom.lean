import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `int_dom` (domination). -/
theorem int_dom_proof : IntDomStmt := by
  intro Ω _ μ f g K hf hf0 hfg hg hgK
  have hI : Integrable f μ := hg.mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun η => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 η)]; exact hfg η)
  exact ⟨hI, (integral_mono hI hg hfg).trans hgK⟩

end CritFPTAS.RD14L.N

import CritFPTAS.ConcreteBDefs

/-! Proof of node `copy_hyps_of_src` (`ConcreteBNodes.lean`). -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-- COPY: source-level copy hypotheses at an admissible activity give `CopyB30.Hyps` at `ξ₃₀` (`combination.md:54–58, 94`). -/
theorem copy_hyps_of_src_proof (k : SrcConst) (τ : KBDTol) {ρa : ℝ} (hρ : ActGood k τ ρa) {d : ℕ}
    (c : CopyB30 d) (g Ddeg : ℕ) (Cpi Cmk E : ℝ)
    (h : copyHypsSrc c g Ddeg Cpi Cmk τ.η τ.α τ.ξL E k ρa) :
    c.Hyps g Ddeg Cpi Cmk τ.η τ.α τ.ξ30 τ.ξL E := by
  obtain ⟨hpos, -, -, hcyc, hscal, henl, -⟩ := hρ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hcyc _ ρa E hpos.le le_rfl h8, hscal _ ρa E hpos.le le_rfl h9,
    henl _ ρa E hpos.le le_rfl h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩

end CritFPTAS.ConcreteB

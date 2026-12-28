import CritFPTAS.ConcreteBDefs

/-! Proof of node `b28_ok_of_src` (`ConcreteBNodes.lean`). -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-- B28: source-level (B28) data at an admissible activity give `B28Pt.Ok` at rate `ξ` (`combination.md:76–80`). -/
theorem b28_ok_of_src_proof (k : SrcConst) (τ : KBDTol) {ρa : ℝ} (hρ : ActGood k τ ρa) {d t : ℕ}
    (b : B28Pt d) (w : Word d t) (lp : List (Letter d) → Fin d → ℂ) (E : ℝ)
    (h : b28OkSrc b w lp k ρa E) : b.Ok w lp τ.ξ E := by
  obtain ⟨hpos, -, -, -, -, -, hload⟩ := hρ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  have hq0 : ∀ i : b.Sites, 0 ≤ load b.Its b.S b.venv i.1 := by
    intro i
    unfold load
    exact Finset.sum_nonneg fun C hC => h2 C (Finset.mem_filter.mp hC).1
  have hs := hload (fun i : b.Sites => load b.Its b.S b.venv i.1) ρa E hpos.le le_rfl hq0 h8
  rw [← Finset.sum_coe_sort b.Sites (fun i => load b.Its b.S b.venv i ^ 2)]
  exact hs

end CritFPTAS.ConcreteB

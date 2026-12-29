import CritFPTAS.ConcreteC4Defs
import CritFPTAS.SCTransportFinal

/-! Proof of node `consts_witness` (`ConcreteC4Nodes.lean`): the constant hypotheses are satisfiable. -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteC4.N

open CritFPTAS.SCB25
open CritFPTAS.ConcreteB (SrcConst)

/-- CONSTS: K-BD source constants with `Src.Ok d` (path cost `1 + lCharge`, root `SCPathCount.n1_cost_L`),
stage-1 constants with `SrcConst.Ok`, and a positive radii map. -/
theorem consts_witness_proof {d : ℕ} (hd : 2 ≤ d) :
    (∃ Src : KBDSrc, Src.Ok d) ∧
      ∃ (k : KBDTol → SrcConst) (r : KBDTol → ℝ → ℝ × ℝ × ℝ), (∀ τ : KBDTol, τ.Pos → (k τ).Ok) ∧
        ∀ τ : KBDTol, τ.Pos → ∀ ρa : ℝ, 0 < ρa → 0 < (r τ ρa).1 ∧ 0 < (r τ ρa).2.1 ∧ 0 < (r τ ρa).2.2 := by
  refine ⟨⟨⟨fun _ _ _ G _ P => 1 + SCPathCount.lCharge G d P, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ?_⟩,
    fun _ => ⟨1, 0, 0, 0, 1, 0, 1, 1, 1, 1⟩, fun _ _ => (1, 1, 1), fun _ _ => ?_, fun _ _ _ _ => ?_⟩
  · exact ⟨SCPathCount.n1_cost_L hd, by norm_num, by norm_num, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
      by norm_num, le_rfl⟩
  · exact ⟨by norm_num, le_rfl, le_rfl, le_rfl, by norm_num, le_rfl, by norm_num, le_rfl, le_rfl, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num⟩

end CritFPTAS.ConcreteC4.N

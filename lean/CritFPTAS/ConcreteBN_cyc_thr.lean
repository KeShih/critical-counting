import CritFPTAS.ConcreteBDefs
import CritFPTAS.SCB25Final

/-! Proof of node `cyc_thr` (`ConcreteBNodes.lean`). -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-- CYC-THR: activity threshold of the cyclic envelope (`combination.md:58`; `SCB25.b27_cyclic`). -/
theorem cyc_thr_proof {ρ₀ C0 ξ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hC0 : 0 ≤ C0) (hξ₁ : 0 < ξ₁) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ {S : Type} [Fintype S] (q : S → ℝ) (ρa E : ℝ), 0 ≤ ρa → ρa ≤ ρ →
      CycEnv q ρa ρ₀ C0 E → ∑ i, q i ^ 2 ≤ ξ₁ * E := by
  obtain ⟨ρ, hρ, hρ₀', hmain⟩ := SCB25.b27_cyclic hρ₀ hC0 hξ₁
  refine ⟨ρ, hρ, hρ₀', ?_⟩
  intro S _ q ρa E hρa hle hE
  obtain ⟨Shp, _, kσ, qσ, Bσ, Z, hk, hq0, hqσ0, hB0, hZ0, hZE, hbound, hsq, hsum⟩ := hE
  exact hmain kσ hk q hq0 qσ hqσ0 Bσ hB0 Z E hZ0 hZE
    (fun i => (hbound i).trans (Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρa hle _) (hqσ0 σ i))) hsq hsum

end CritFPTAS.ConcreteB

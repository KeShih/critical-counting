import CritFPTAS.ConcreteBDefs
import CritFPTAS.SCB25Final

/-! Proof of node `scal_thr` (`ConcreteBNodes.lean`). -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-- SCAL-THR: activity threshold of the scalar envelope (`combination.md:58`; `SCB25.b27_scalar`). -/
theorem scal_thr_proof {ρ₀ C0 CU ξ₂ : ℝ} (hρ₀ : 0 < ρ₀) (hC0 : 0 ≤ C0) (hCU : 0 ≤ CU) (hξ₂ : 0 < ξ₂) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ {S : Type} [Fintype S] (q : S → ℝ) (ρa E : ℝ), 0 ≤ ρa → ρa ≤ ρ →
      ScalEnv q ρa ρ₀ C0 CU E → ∑ i, q i ^ 2 ≤ ξ₂ * E := by
  obtain ⟨ρ, hρ, hρ₀', hmain⟩ := SCB25.b27_scalar hρ₀ hC0 hCU hξ₂
  refine ⟨ρ, hρ, hρ₀', ?_⟩
  intro S _ q ρa E hρa hle hE
  obtain ⟨Shp, _, kσ, uσ, Bσ, hk, hq0, huσ0, hB0, hE0, hbound, hsq, hsum⟩ := hE
  exact hmain kσ hk q hq0 uσ huσ0 Bσ hB0 E hE0
    (fun i => (hbound i).trans (Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρa hle _) (huσ0 σ i))) hsq hsum

end CritFPTAS.ConcreteB

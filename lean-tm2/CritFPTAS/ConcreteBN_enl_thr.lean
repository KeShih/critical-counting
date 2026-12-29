import CritFPTAS.ConcreteBDefs
import CritFPTAS.SCB25Final

/-! Proof of node `enl_thr` (`ConcreteBNodes.lean`). -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-- ENL-THR: activity threshold of the enlarged-support envelope (`combination.md:58`; `SCB25.b27_b22_z10_enl`). -/
theorem enl_thr_proof {η ρ₀ C0 ξ₃ : ℝ} (hη : 0 < η) (hρ₀ : 0 < ρ₀) (hC0 : 0 ≤ C0) (hξ₃ : 0 < ξ₃) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ {S : Type} [Fintype S] (q : S → ℝ) (ρa E : ℝ), 0 ≤ ρa → ρa ≤ ρ →
      EnlEnv q ρa η C0 E → ∑ i, q i ^ 2 ≤ ξ₃ * E := by
  classical
  obtain ⟨ρ, hρ, hρ₀', hmain⟩ := SCB25.b27_b22_z10_enl hη hρ₀ hC0 hξ₃
  refine ⟨ρ, hρ, hρ₀', ?_⟩
  intro S _ q ρa E hρa hle hE
  obtain ⟨ι, _, supp, Pc, rd, v, p, pos, hinj, hv, hp, hq0, hE0, hcover, hload, hsq, hq⟩ := hE
  have hload' : ∀ j, ∑ C, (if j ∈ Pc C then v C * Real.exp (η * rd C j) else 0) ≤ ρ * p j :=
    fun j => (hload j).trans (mul_le_mul_of_nonneg_right hle (hp j))
  have hT := hmain supp Pc rd v hv hcover p E hE0 hload' hsq (Finset.univ.image pos)
  set L : ℤ → ℝ := fun j => ∑ C, if j ∈ supp C then v C else 0 with hL
  have h1 : ∑ i, q i ^ 2 ≤ ∑ i, L (pos i) ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hq0 i) (hq i) 2
  have h2 : ∑ i, L (pos i) ^ 2 = ∑ j ∈ Finset.univ.image pos, L j ^ 2 := by
    rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
  calc ∑ i, q i ^ 2 ≤ ∑ i, L (pos i) ^ 2 := h1
    _ = ∑ j ∈ Finset.univ.image pos, L j ^ 2 := h2
    _ ≤ ξ₃ * E := hT

end CritFPTAS.ConcreteB

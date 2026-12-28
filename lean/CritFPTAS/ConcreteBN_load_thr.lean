import CritFPTAS.ConcreteBN_cyc_thr
import CritFPTAS.ConcreteBN_scal_thr
import CritFPTAS.ConcreteBN_enl_thr

/-! Proof of node `load_thr` (`ConcreteBNodes.lean`). -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-- LOAD-THR: activity threshold of the three-family (B28) load envelope (`combination.md:80`; `SCB25.b27_total`). -/
theorem load_thr_proof (k : SrcConst) (hk : k.Ok) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Type} [Fintype S] (q : S → ℝ) (ρa E : ℝ), 0 ≤ ρa → ρa ≤ ρ →
      (∀ i, 0 ≤ q i) → LoadEnv q ρa k E → ∑ i, q i ^ 2 ≤ ξ * E := by
  obtain ⟨hρ₀, hCcyc, hCscal, hCUs, hηE, hCenl, -, -, -, -⟩ := hk
  have hξ9 : 0 < ξ / 9 := by positivity
  obtain ⟨ρ₁, hρ₁, -, h₁⟩ := cyc_thr_proof hρ₀ hCcyc hξ9
  obtain ⟨ρ₂, hρ₂, -, h₂⟩ := scal_thr_proof hρ₀ hCscal hCUs hξ9
  obtain ⟨ρ₃, hρ₃, -, h₃⟩ := enl_thr_proof hηE hρ₀ hCenl hξ9
  refine ⟨min (min ρ₁ ρ₂) ρ₃, lt_min (lt_min hρ₁ hρ₂) hρ₃, ?_⟩
  intro S _ q ρa E hρa hle hq0 hL
  obtain ⟨q₁, q₂, q₃, hsplit, hc, hs, he⟩ := hL
  have hle₁ : ρa ≤ ρ₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle₂ : ρa ≤ ρ₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle₃ : ρa ≤ ρ₃ := hle.trans (min_le_right _ _)
  have h := SCB25.b27_total q q₁ q₂ q₃ hq0 hsplit (h₁ q₁ ρa E hρa hle₁ hc) (h₂ q₂ ρa E hρa hle₂ hs)
    (h₃ q₃ ρa E hρa hle₃ he)
  calc ∑ i, q i ^ 2 ≤ 3 * (ξ / 9 + ξ / 9 + ξ / 9) * E := h
    _ = ξ * E := by ring

end CritFPTAS.ConcreteB

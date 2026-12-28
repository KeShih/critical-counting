import CritFPTAS.ConcreteBN_load_thr

/-! Proof of node `act_exists` (`ConcreteBNodes.lean`). -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteB

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCB25
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-- ACT: every positive tolerance package has an admissible activity, "activity last" (`combination.md:101, 118`). -/
theorem act_exists_proof (k : SrcConst) (hk : k.Ok) (τ : KBDTol) (hτ : τ.Pos) : ∃ ρa : ℝ, ActGood k τ ρa := by
  have hk' := hk
  obtain ⟨hρ₀, hCcyc, hCscal, hCUs, hηE, hCenl, -, -, -, hρmax⟩ := hk'
  obtain ⟨-, -, -, hξ, hρ, -, -, hξ30, -, -⟩ := hτ
  have hξ9 : 0 < τ.ξ30 / 9 := by positivity
  obtain ⟨ρ₁, hρ₁, -, h₁⟩ := cyc_thr_proof hρ₀ hCcyc hξ9
  obtain ⟨ρ₂, hρ₂, -, h₂⟩ := scal_thr_proof hρ₀ hCscal hCUs hξ9
  obtain ⟨ρ₃, hρ₃, -, h₃⟩ := enl_thr_proof hηE hρ₀ hCenl hξ9
  obtain ⟨ρ₄, hρ₄, h₄⟩ := load_thr_proof k hk hξ
  set ρa := min (min (min ρ₁ ρ₂) (min ρ₃ ρ₄)) (min k.ρmax τ.ρ) with hρa
  have hpos : 0 < ρa := lt_min (lt_min (lt_min hρ₁ hρ₂) (lt_min hρ₃ hρ₄)) (lt_min hρmax hρ)
  have hA : ρa ≤ min (min ρ₁ ρ₂) (min ρ₃ ρ₄) := min_le_left _ _
  have hB : ρa ≤ min k.ρmax τ.ρ := min_le_right _ _
  have l₁ : ρa ≤ ρ₁ := hA.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l₂ : ρa ≤ ρ₂ := hA.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l₃ : ρa ≤ ρ₃ := hA.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l₄ : ρa ≤ ρ₄ := hA.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρa, hpos, hB.trans (min_le_left _ _), hB.trans (min_le_right _ _), ?_, ?_, ?_, ?_⟩
  · intro S _ q ρ' E h0 hle hc
    exact h₁ q ρ' E h0 (hle.trans l₁) hc
  · intro S _ q ρ' E h0 hle hs
    exact h₂ q ρ' E h0 (hle.trans l₂) hs
  · intro S _ q ρ' E h0 hle he
    exact h₃ q ρ' E h0 (hle.trans l₃) he
  · intro S _ q ρ' E h0 hle hq hL
    exact h₄ q ρ' E h0 (hle.trans l₄) hq hL

end CritFPTAS.ConcreteB

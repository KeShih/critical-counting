import CritFPTAS.SCProbDV

/-!
# snprob node `y6_check` (CONSUMER-CHECKS: the (Y6) composition check of DV)

Frozen statement: `CritFPTAS.SCProb.y6_check` (`SCProbNodes.lean:394`); `may_assume`: none.
Design: `formalization/reports/SCPROB-design.md` §11.4 and §12.

Source (`proof/static.md:161`): "Its π_H mean is α Σ L_zΔ_z². Its log moment under π_G costs
Cα² Σ L_zΔ_z² … The entropy variational inequality with small fixed α proves (Y6)."

Proof: DV (`CritFPTAS.SCProb.dv_gibbs πH πG F`, `SCProbDV`, proved) gives
`E_{π_H} F ≤ KL(π_H‖π_G) + log E_{π_G} e^F`; with `hmean` and `hmom` this is
`αQ ≤ KL + C₁α²Q + P`.  Since `C₁α ≤ 1/2` and `αQ ≥ 0`, `C₁α · αQ ≤ αQ/2`, hence
`αQ/2 ≤ KL + P`, i.e. `Q ≤ (2/α)(KL + P)` (`div_mul_eq_mul_div`, `le_div_iff₀`, `nlinarith` with
the product hint `(1/2 − C₁α)·(αQ) ≥ 0`).

Reused (exact names): `CritFPTAS.SCProb.dv_gibbs`, `CritFPTAS.SCProb.kl` (`SCProbDV`); Mathlib
`div_mul_eq_mul_div`, `le_div_iff₀`, `mul_nonneg`, `sub_nonneg`.  No new mathematics: this node
checks that (Y6) is an instance of DV with the linear test.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real

/-- **(Y6) composition check** (`dv_gibbs` with the linear test): if the test `F` has `π_H`-mean
`αQ` (`Q = Σ_z L_zΔ_z² ≥ 0`) and log moment `log E_{π_G} e^F ≤ C₁α²Q + P` under `π_G`, then for
`C₁α ≤ 1/2`: `Q ≤ (2/α)(KL(π_H‖π_G) + P)`.
Source (`proof/static.md:161`): "Its π_H mean is α Σ L_zΔ_z². Its log moment under π_G costs
Cα² Σ L_zΔ_z² … The cost is at most C Σ (α² L_zΔ_z² + L_z²) by Young's inequality. The entropy
variational inequality with small fixed α proves (Y6)." -/
theorem y6_check {Ω : Type*} [Fintype Ω] (πG πH F : Ω → ℝ) (hG : ∀ ω, 0 ≤ πG ω)
    (hH : ∀ ω, 0 ≤ πH ω) (hH1 : ∑ ω, πH ω = 1) (hac : ∀ ω, πG ω = 0 → πH ω = 0)
    {α Q P C₁ : ℝ} (hα : 0 < α) (hQ : 0 ≤ Q) (hC₁ : 0 ≤ C₁) (hsmall : C₁ * α ≤ 1 / 2)
    (hmean : ∑ ω, πH ω * F ω = α * Q)
    (hmom : Real.log (∑ ω, πG ω * Real.exp (F ω)) ≤ C₁ * α ^ 2 * Q + P) :
    Q ≤ 2 / α * (kl πH πG + P) := by
  have h := CritFPTAS.SCProb.dv_gibbs πH πG F hH hH1 hG hac
  rw [hmean] at h
  have hprod : 0 ≤ (1 / 2 - C₁ * α) * (α * Q) :=
    mul_nonneg (sub_nonneg.2 hsmall) (mul_nonneg hα.le hQ)
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]
  nlinarith

/-- Alias of `N.y6_check` under the name requested by the prover task (same type: the frozen
statement `SCProbNodes.lean:394`, verbatim). -/
theorem y6_check_proof {Ω : Type*} [Fintype Ω] (πG πH F : Ω → ℝ) (hG : ∀ ω, 0 ≤ πG ω)
    (hH : ∀ ω, 0 ≤ πH ω) (hH1 : ∑ ω, πH ω = 1) (hac : ∀ ω, πG ω = 0 → πH ω = 0)
    {α Q P C₁ : ℝ} (hα : 0 < α) (hQ : 0 ≤ Q) (hC₁ : 0 ≤ C₁) (hsmall : C₁ * α ≤ 1 / 2)
    (hmean : ∑ ω, πH ω * F ω = α * Q)
    (hmom : Real.log (∑ ω, πG ω * Real.exp (F ω)) ≤ C₁ * α ^ 2 * Q + P) :
    Q ≤ 2 / α * (kl πH πG + P) :=
  y6_check πG πH F hG hH hH1 hac hα hQ hC₁ hsmall hmean hmom

end CritFPTAS.SCProb.N

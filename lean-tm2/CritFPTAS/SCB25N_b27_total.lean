import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `b27_total` (`proof/combination.md:56`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset

/-- Proof of node `b27_total` (`proof/combination.md:56`). -/
theorem b27_total_proof {Site : Type*} [Fintype Site] (q qCyc qScal qMod : Site → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hsplit : ∀ i, q i ≤ qCyc i + qScal i + qMod i)
    {ξ₁ ξ₂ ξ₃ E : ℝ}
    (hCyc : ∑ i, qCyc i ^ 2 ≤ ξ₁ * E) (hScal : ∑ i, qScal i ^ 2 ≤ ξ₂ * E)
    (hMod : ∑ i, qMod i ^ 2 ≤ ξ₃ * E) :
    ∑ i, q i ^ 2 ≤ 3 * (ξ₁ + ξ₂ + ξ₃) * E := by
  have hpt : ∀ i, q i ^ 2 ≤ 3 * (qCyc i ^ 2 + qScal i ^ 2 + qMod i ^ 2) := fun i => by
    have h1 : q i ^ 2 ≤ (qCyc i + qScal i + qMod i) ^ 2 :=
      pow_le_pow_left₀ (hq0 i) (hsplit i) 2
    have h2 : (qCyc i + qScal i + qMod i) ^ 2 ≤ 3 * (qCyc i ^ 2 + qScal i ^ 2 + qMod i ^ 2) := by
      nlinarith [sq_nonneg (qCyc i - qScal i), sq_nonneg (qScal i - qMod i),
        sq_nonneg (qMod i - qCyc i)]
    linarith
  calc ∑ i, q i ^ 2 ≤ ∑ i, 3 * (qCyc i ^ 2 + qScal i ^ 2 + qMod i ^ 2) :=
        sum_le_sum fun i _ => hpt i
    _ = 3 * (∑ i, qCyc i ^ 2 + ∑ i, qScal i ^ 2 + ∑ i, qMod i ^ 2) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    _ ≤ 3 * (ξ₁ * E + ξ₂ * E + ξ₃ * E) := by linarith
    _ = 3 * (ξ₁ + ξ₂ + ξ₃) * E := by ring

end CritFPTAS.SCB25

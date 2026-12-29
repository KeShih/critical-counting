import CritFPTAS.SCProbTilt

/-!
# snprob node `tilt_core_const` (CONSUMER-CHECKS: TILT-CORE v0 recovered)

Frozen statement: `CritFPTAS.SCProb.tilt_core_const` (`SCProbNodes.lean:308`); `may_assume`: none.
Design: `formalization/reports/SCPROB-design.md` §11.3 and §12.

Proof: the row-dependent TILT-CORE v1 `CritFPTAS.SCProb.tilt_core` (`SCProbTilt`, proved) at the
constant row bound `ε i := ε`; its error term `∑ i ∈ J, ε ^ 2` is `ε ^ 2 * J.card`
(`Finset.sum_const`, `nsmul_eq_mul`, `mul_comm`).  This is the planner's proof from
`scratch/snprob/PlanConvTest.lean`, unchanged.

Reused: `CritFPTAS.SCProb.tilt_core`, `flipAt`, `hbRes`, `sqSum` (`SCProbTilt`), `kl` (`SCProbDV`);
Mathlib `Finset.sum_const`, `nsmul_eq_mul`, `mul_comm`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {ι : Type*}

/-- **TILT-CORE v0 recovered** (constant `ε`; the frozen v0 statement of `tilt_core`, now a
corollary of the row-dependent v1).  Source (G6 S3): "E_ν Σ_J S_i² ≤ C(Σ L_iz B_iz + ε²|J|) +
C(‖L_J‖‖B_J‖)·KL(ν‖μ)". -/
theorem tilt_core_const (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (J : Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) {ε κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ i ∈ J, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ i ∈ J, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ i ∈ J, ∀ σ, 0 < μ σ → |ξ i σ| ≤ ε)
    (hflip : ∀ i ∈ J, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) → |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, L i z * B j z) * x j ≤ κ * ∑ i ∈ J, x i ^ 2) :
    ∑ σ, ν σ * sqSum J S σ ≤
      2 * ((∑ i ∈ J, ∑ z, L i z * B i z) + ε ^ 2 * J.card) + 8 * κ * kl ν μ := by
  have h := tilt_core μ hμ hμ1 ν hν hν1 hac J S ξ c L B hL hB (fun _ => ε) hκ hrep homit hc hξ
    hflip hnorm
  simpa [sum_const, nsmul_eq_mul, mul_comm] using h

/-- Alias of `N.tilt_core_const` under the name requested by the prover task (same type: the
frozen statement `SCProbNodes.lean:308`, verbatim). -/
theorem tilt_core_const_proof (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (J : Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) {ε κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ i ∈ J, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ i ∈ J, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ i ∈ J, ∀ σ, 0 < μ σ → |ξ i σ| ≤ ε)
    (hflip : ∀ i ∈ J, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) → |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, L i z * B j z) * x j ≤ κ * ∑ i ∈ J, x i ^ 2) :
    ∑ σ, ν σ * sqSum J S σ ≤
      2 * ((∑ i ∈ J, ∑ z, L i z * B i z) + ε ^ 2 * J.card) + 8 * κ * kl ν μ :=
  tilt_core_const μ hμ hμ1 ν hν hν1 hac J S ξ c L B hL hB hκ hrep homit hc hξ hflip hnorm

end CritFPTAS.SCProb.N

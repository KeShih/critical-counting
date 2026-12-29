import CritFPTAS.SCProbTilt
import CritFPTAS.SCProbDefs

/-!
# snprob node `tilt_core_hc` (TILT-HC: TILT-CORE at the hard-core Gibbs measure)

Frozen statement: `CritFPTAS.SCProb.tilt_core_hc` (`SCProbNodes.lean:183`); `may_assume`:
`hcMu_prob`, `hbRes_hcMu`, taken as the explicit hypotheses `H_hcMu_prob`, `H_hbRes_hcMu` (the
frozen statements' types, specialised to the node's own `Z`, universe-safe; convention of
`formalization/reports/SCPROB-design.md` §12.2).  Design: `SCPROB-design.md` §11–§12.

Proof (the planner's tested proof, `scratch/snprob/PlanConvTest.lean`, copied): `H_hcMu_prob` makes
`hcMu G lam` a probability on `Z → Bool`; apply `tilt_core` (`SCProbTilt`) at `μ := hcMu G lam`;
its representation hypothesis `S i σ = Σ_z c i z σ · hbRes μ z σ + ξ i σ` (on feasible `σ`) follows
from the node's `hrep` after rewriting every summand with `H_hbRes_hcMu`.

Reused (exact names): `CritFPTAS.SCProb.tilt_core`, `hbRes`, `flipAt`, `sqSum` (`SCProbTilt`),
`CritFPTAS.SCProb.kl` (`SCProbDV`), `CritFPTAS.SCProb.occSet`, `hcMu` (`SCProbDefs`); Mathlib
`Finset.sum_congr`.  No new mathematics: this node is the instance claim "the hard-core Gibbs
measure is an instance of TILT-CORE".
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCProb.N

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {ι : Type*}

/-- node `tilt_core_hc` (`may_assume`: `hcMu_prob`, `hbRes_hcMu`, as explicit hypotheses
specialised to the node's `Z`).
**TILT-HC** (TILT-CORE at the hard-core Gibbs measure, with the (K3) residual written out;
the design's claim "the hard-core Gibbs measure is an instance").
Source (`G6-levels-projection-stops-shortening.md`, S3): "Fix a finite hard-core Gibbs measure μ,
functions S_i = Σ_z c_iz D_z + ξ_i with c_iz omitting σ_z, |c_iz| ≤ L_iz, flip bounds B_iz,
|ξ_i| ≤ ε, and any law ν. Then: E_ν Σ_J S_i² ≤ C(Σ L_iz B_iz + ε²|J|) + C(‖L_J‖‖B_J‖)·KL(ν‖μ)". -/
theorem tilt_core_hc
    (H_hcMu_prob : ∀ (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ),
      (∀ z, 0 ≤ lam z) → (∀ σ, 0 ≤ hcMu G lam σ) ∧ ∑ σ, hcMu G lam σ = 1)
    (H_hbRes_hcMu : ∀ (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ),
      (∀ z, 0 ≤ lam z) → ∀ (σ : Z → Bool), 0 < hcMu G lam σ → ∀ (z : Z),
      hbRes (hcMu G lam) z σ = (if σ z then 1 else 0) -
        lam z / (1 + lam z) * (if ∀ w ∈ occSet σ, ¬ G.Adj z w then 1 else 0))
    (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 ≤ lam z)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, hcMu G lam σ = 0 → ν σ = 0) (J : Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (ε : ι → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < hcMu G lam σ → S i σ = ∑ z, c i z σ *
      ((if σ z then 1 else 0) - lam z / (1 + lam z) * (if ∀ w ∈ occSet σ, ¬ G.Adj z w then 1 else 0)) +
        ξ i σ)
    (homit : ∀ i ∈ J, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ i ∈ J, ∀ z σ, 0 < hcMu G lam σ → |c i z σ| ≤ L i z)
    (hξ : ∀ i ∈ J, ∀ σ, 0 < hcMu G lam σ → |ξ i σ| ≤ ε i)
    (hflip : ∀ i ∈ J, ∀ z σ, 0 < hcMu G lam σ → 0 < hcMu G lam (flipAt σ z) →
      |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, L i z * B j z) * x j ≤ κ * ∑ i ∈ J, x i ^ 2) :
    ∑ σ, ν σ * sqSum J S σ ≤
      2 * ((∑ i ∈ J, ∑ z, L i z * B i z) + ∑ i ∈ J, ε i ^ 2) + 8 * κ * kl ν (hcMu G lam) := by
  obtain ⟨h0, h1⟩ := H_hcMu_prob G lam hlam
  refine tilt_core (hcMu G lam) h0 h1 ν hν hν1 hac J S ξ c L B hL hB ε hκ ?_ homit hc hξ hflip hnorm
  intro i hi σ hσ
  rw [hrep i hi σ hσ]
  congr 1
  exact sum_congr rfl fun z _ => by rw [H_hbRes_hcMu G lam hlam σ hσ z]

/-- Alias of `N.tilt_core_hc` under the name requested by the prover task (same type). -/
theorem tilt_core_hc_proof
    (H_hcMu_prob : ∀ (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ),
      (∀ z, 0 ≤ lam z) → (∀ σ, 0 ≤ hcMu G lam σ) ∧ ∑ σ, hcMu G lam σ = 1)
    (H_hbRes_hcMu : ∀ (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ),
      (∀ z, 0 ≤ lam z) → ∀ (σ : Z → Bool), 0 < hcMu G lam σ → ∀ (z : Z),
      hbRes (hcMu G lam) z σ = (if σ z then 1 else 0) -
        lam z / (1 + lam z) * (if ∀ w ∈ occSet σ, ¬ G.Adj z w then 1 else 0))
    (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 ≤ lam z)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, hcMu G lam σ = 0 → ν σ = 0) (J : Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (ε : ι → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < hcMu G lam σ → S i σ = ∑ z, c i z σ *
      ((if σ z then 1 else 0) - lam z / (1 + lam z) * (if ∀ w ∈ occSet σ, ¬ G.Adj z w then 1 else 0)) +
        ξ i σ)
    (homit : ∀ i ∈ J, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ i ∈ J, ∀ z σ, 0 < hcMu G lam σ → |c i z σ| ≤ L i z)
    (hξ : ∀ i ∈ J, ∀ σ, 0 < hcMu G lam σ → |ξ i σ| ≤ ε i)
    (hflip : ∀ i ∈ J, ∀ z σ, 0 < hcMu G lam σ → 0 < hcMu G lam (flipAt σ z) →
      |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, L i z * B j z) * x j ≤ κ * ∑ i ∈ J, x i ^ 2) :
    ∑ σ, ν σ * sqSum J S σ ≤
      2 * ((∑ i ∈ J, ∑ z, L i z * B i z) + ∑ i ∈ J, ε i ^ 2) + 8 * κ * kl ν (hcMu G lam) :=
  tilt_core_hc H_hcMu_prob H_hbRes_hcMu G lam hlam ν hν hν1 hac J S ξ c L B hL hB ε hκ hrep homit
    hc hξ hflip hnorm

end CritFPTAS.SCProb.N

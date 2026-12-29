import CritFPTAS.SCProbTilt

/-!
# snprob node `n9_rec_check` (CONSUMER-CHECKS: (N9) record version with the (N13) entropy comparison)

Frozen statement: `CritFPTAS.SCProb.n9_rec_check` (`SCProbNodes.lean:356`); `may_assume`: none.
Design: `formalization/reports/SCPROB-design.md` §11.4 and §12.

Proof: TILT-CORE record version (`tilt_core_rec`, `SCProbTilt`) gives the bound with
`8κ (KL(ν‖μ) + H_ν(R))`.  The record entropy is then bounded by comparison with the positive
weights `wR` on the record values ((N13), `levels.md:205`: "Comparison to these normalized weights
bounds entropy"): with the record law `p r = Σ_{R σ = r} ν σ` (a probability, by
`Finset.sum_fiberwise`), DV at `F = 0` (`dv_gibbs`, `SCProbDV`) gives
`−Σ_r p r log p r ≤ log Σ_r wR r − Σ_r p r log wR r`, and
`Σ_r p r log wR r = Σ_σ ν σ log wR (R σ)` (again `Finset.sum_fiberwise`).  Multiply by `8κ ≥ 0`.

The entropy comparison is the proof of `CritFPTAS.SCProb.Check.n13_check` (`SCProbChecks`) rerun
verbatim at a universe-polymorphic record type: `n13_check` is stated for `ρ : Type` (universe 0),
while the frozen node has `ρ : Type*`, so it cannot be applied directly (helper
`n9_rec_check_ent_le` below).

Reused (exact names): `CritFPTAS.SCProb.tilt_core_rec`, `flipAt`, `hbRes`, `sqSum` (`SCProbTilt`);
`CritFPTAS.SCProb.dv_gibbs`, `kl`, `entR` (`SCProbDV`); proof pattern of
`CritFPTAS.SCProb.Check.n13_check`; Mathlib `Finset.sum_fiberwise`, `Finset.sum_mul`,
`Finset.sum_sub_distrib`, `Real.log_div`, `mul_le_mul_of_nonneg_left`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCProb.N

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {ι : Type*}

/-- (N13) entropy comparison at a universe-polymorphic record type (the proof of
`Check.n13_check`, which is stated for `ρ : Type`): for a probability `p` and positive weights `w`,
`−Σ p log p ≤ log Σ w − Σ p log w`. -/
theorem n9_rec_check_ent_le {ρ : Type*} [Fintype ρ] (p w : ρ → ℝ) (hp : ∀ r, 0 ≤ p r)
    (hp1 : ∑ r, p r = 1) (hw : ∀ r, 0 < w r) :
    -∑ r, p r * Real.log (p r) ≤ Real.log (∑ r, w r) - ∑ r, p r * Real.log (w r) := by
  have h := dv_gibbs p w (fun _ => 0) hp hp1 (fun r => (hw r).le)
    (fun r h => absurd h (hw r).ne')
  simp only [mul_zero, sum_const_zero, Real.exp_zero, mul_one] at h
  have e : kl p w = ∑ r, p r * Real.log (p r) - ∑ r, p r * Real.log (w r) := by
    simp only [kl, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rcases (hp r).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_div hpos.ne' (hw r).ne']; ring
  rw [e] at h
  linarith

/-- The record entropy under `ν` is at most `log Σ_r wR r − E_ν log wR(R)` for positive weights
`wR` on the record values ((N13) applied to the record law `p r = Σ_{R σ = r} ν σ`). -/
theorem n9_rec_check_entR_le {Ω ρ : Type*} [Fintype Ω] [Fintype ρ] [DecidableEq ρ]
    (ν : Ω → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1) (R : Ω → ρ) (wR : ρ → ℝ)
    (hwR : ∀ r, 0 < wR r) :
    entR ν R ≤ Real.log (∑ r, wR r) - ∑ σ, ν σ * Real.log (wR (R σ)) := by
  set p : ρ → ℝ := fun r => ∑ σ ∈ univ.filter (fun σ => R σ = r), ν σ with hp
  have hp0 : ∀ r, 0 ≤ p r := fun r => sum_nonneg fun σ _ => hν σ
  have hp1 : ∑ r, p r = 1 := by rw [← hν1]; exact sum_fiberwise univ R ν
  have hfib : ∑ σ, ν σ * Real.log (wR (R σ)) = ∑ r, p r * Real.log (wR r) := by
    rw [← sum_fiberwise univ R (fun σ => ν σ * Real.log (wR (R σ)))]
    refine sum_congr rfl fun r _ => ?_
    rw [hp, sum_mul]
    exact sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2]
  have h := n9_rec_check_ent_le p wR hp0 hp1 hwR
  rw [hfib]
  exact h

/-- node `n9_rec_check` (`may_assume`: none).
**(N9) record version with the (N13) entropy comparison** (`tilt_core_rec` + `entR` bounded by
comparison with positive weights `wR` on the record values).
Source (`proof/levels.md:115`): "For a set selected by a finite random record R made from the
sample, apply (N9) to each conditional law and average. Replace |J| by its expectation and K by
K + H_ν(R)"; (`levels.md:205`, (N13)): "Comparison to these normalized weights bounds entropy by
C Z plus A times the expected sum of level times size." -/
theorem n9_rec_check {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (R : (Z → Bool) → ρ) (Jr : ρ → Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (ε : ι → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ r, ∀ i ∈ Jr r, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ r, ∀ i ∈ Jr r, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ r, ∀ i ∈ Jr r, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ r, ∀ i ∈ Jr r, ∀ σ, 0 < μ σ → |ξ i σ| ≤ ε i)
    (hflip : ∀ r, ∀ i ∈ Jr r, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) →
      |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ r, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ Jr r, ∑ j ∈ Jr r, x i * (∑ z, L i z * B j z) * x j ≤ κ * ∑ i ∈ Jr r, x i ^ 2)
    (wR : ρ → ℝ) (hwR : ∀ r, 0 < wR r) :
    ∑ σ, ν σ * sqSum (Jr (R σ)) S σ ≤
      2 * ∑ σ, ν σ * ((∑ i ∈ Jr (R σ), ∑ z, L i z * B i z) + ∑ i ∈ Jr (R σ), ε i ^ 2) +
        8 * κ * (kl ν μ + (Real.log (∑ r, wR r) - ∑ σ, ν σ * Real.log (wR (R σ)))) := by
  have h1 := tilt_core_rec μ hμ hμ1 ν hν hν1 hac R Jr S ξ c L B hL hB ε hκ hrep homit hc hξ
    hflip hnorm
  have h2 := n9_rec_check_entR_le ν hν hν1 R wR hwR
  have h3 : 8 * κ * (kl ν μ + entR ν R) ≤
      8 * κ * (kl ν μ + (Real.log (∑ r, wR r) - ∑ σ, ν σ * Real.log (wR (R σ)))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- The node theorem under the name requested by the proving workflow (same type, verbatim). -/
theorem n9_rec_check_proof {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (R : (Z → Bool) → ρ) (Jr : ρ → Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (ε : ι → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ r, ∀ i ∈ Jr r, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ r, ∀ i ∈ Jr r, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ r, ∀ i ∈ Jr r, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ r, ∀ i ∈ Jr r, ∀ σ, 0 < μ σ → |ξ i σ| ≤ ε i)
    (hflip : ∀ r, ∀ i ∈ Jr r, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) →
      |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hnorm : ∀ r, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i ∈ Jr r, ∑ j ∈ Jr r, x i * (∑ z, L i z * B j z) * x j ≤ κ * ∑ i ∈ Jr r, x i ^ 2)
    (wR : ρ → ℝ) (hwR : ∀ r, 0 < wR r) :
    ∑ σ, ν σ * sqSum (Jr (R σ)) S σ ≤
      2 * ∑ σ, ν σ * ((∑ i ∈ Jr (R σ), ∑ z, L i z * B i z) + ∑ i ∈ Jr (R σ), ε i ^ 2) +
        8 * κ * (kl ν μ + (Real.log (∑ r, wR r) - ∑ σ, ν σ * Real.log (wR (R σ)))) :=
  n9_rec_check μ hμ hμ1 ν hν hν1 hac R Jr S ξ c L B hL hB ε hκ hrep homit hc hξ hflip hnorm wR hwR

end CritFPTAS.SCProb.N

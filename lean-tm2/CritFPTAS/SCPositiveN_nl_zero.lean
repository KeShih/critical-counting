import CritFPTAS.SCPositiveSplit
import CritFPTAS.SCPositiveN_nl_red

/-!
# SC-POSITIVE node `[NL-ZERO]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §13–§14. Proves
`nl_zero_proof : PosNLZeroStmt`. AI work, not human-reviewed.

Source (positive.md §5): "The spins of rate zero need not be revealed, since the remaining
restrictions of `B` are constant by connectivity of feasible flips."

Proof. Fix `σ` and a configuration `σ'` on its fiber off `Z` (`σ' = σ` off `Z`).
* If `σ'` is infeasible (`hcWeight σ' = 0`), then `μ σ' = 0` and `ν σ' = 0`.
* If `σ'` is feasible, zero the sites of `Z` one at a time (`abs_sub_zeroOut_le` of [NL-RED],
  applied with the flip bound `max h 0`, which is nonnegative and vanishes on `Z`): every
  intermediate configuration lies below `σ'`, hence is feasible (`hcWeight_pos_of_le`), so
  `B σ' = B (zeroOut Z σ')`; and `zeroOut Z σ' = zeroOut Z σ` because `σ'` and `σ` agree off `Z`.
Hence `ν σ' = μ σ' · k` on the whole fiber with the single constant
`k = e^{B(zeroOut Z σ)} / Σ_ω μ ω e^{B ω}` (definition `SCProb.tilt`), the two conditional laws on the
fiber coincide, and every logarithm in `condKL` is `log (x / x) = 0` (Lean's `x / 0 = 0`,
`log 0 = 0` cover the degenerate cases `x = 0`, `k = 0` without side conditions).

Reused: `abs_sub_zeroOut_le`, `zeroOut` (`SCPositiveN_nl_red`, sorry-free); `SCProb.hcWeight`,
`SCProb.hcMu`, `SCProb.tilt`; Mathlib `mul_div_mul_right`, `div_self`, `Real.log_one`,
`abs_nonpos_iff`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

section nlzero

/-- `log ((a/M) / ((a k)/(M k))) = 0` for all reals (with Lean's `x / 0 = 0` and `log 0 = 0`). -/
lemma log_div_rescale_eq_zero (a M k : ℝ) : Real.log ((a / M) / ((a * k) / (M * k))) = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [mul_div_mul_right _ _ hk]
    by_cases hx : a / M = 0
    · simp [hx]
    · rw [div_self hx, Real.log_one]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- If `ν` is a constant multiple of `μ` on the fiber of `σ` off `J`, the conditional relative
entropy on that fiber vanishes. -/
lemma condKL_eq_zero_of_prop (μ ν : (V → Bool) → ℝ) (J : Finset V) (σ : V → Bool) (k : ℝ)
    (hk : ∀ σ' ∈ fiberOff J σ, ν σ' = μ σ' * k) : condKL μ ν J σ = 0 := by
  unfold condKL
  have hsum : ∑ ω ∈ fiberOff J σ, ν ω = (∑ ω ∈ fiberOff J σ, μ ω) * k := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl hk
  rw [hsum]
  refine Finset.sum_eq_zero fun σ' hσ' => ?_
  rw [hk σ' hσ', log_div_rescale_eq_zero, mul_zero]

/-- Hard-core weights are nonnegative for nonnegative activities. -/
lemma hcWeight_nonneg_of (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ}
    (hlam : ∀ x, 0 ≤ lam x) (σ : V → Bool) : 0 ≤ SCProb.hcWeight G lam σ := by
  unfold SCProb.hcWeight
  split_ifs
  · exact Finset.prod_nonneg fun x _ => hlam x
  · exact le_rfl

end nlzero

/-- **[NL-ZERO]** (positive.md §5, quoted in the module docstring). -/
theorem nl_zero_proof : PosNLZeroStmt := by
  intro V _ _ G _ lam hlam B h hB Z hZ
  unfold condKLE
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [condKL_eq_zero_of_prop _ _ Z σ
    (Real.exp (B (zeroOut Z σ)) / ∑ ω', SCProb.hcMu G lam ω' * Real.exp (B ω')) ?_, mul_zero]
  intro σ' hσ'
  have hagree : ∀ y, y ∉ Z → σ' y = σ y := by
    simpa [fiberOff] using hσ'
  have hzo : zeroOut Z σ' = zeroOut Z σ := by
    funext x
    unfold zeroOut
    by_cases hx : x ∈ Z
    · simp [hx]
    · simp [hx, hagree x hx]
  unfold SCProb.tilt
  rcases (hcWeight_nonneg_of G hlam σ').eq_or_lt with h0 | hp
  · have hμ0 : SCProb.hcMu G lam σ' = 0 := by
      unfold SCProb.hcMu; rw [← h0, zero_div]
    rw [hμ0]; simp
  · have hB0 : B σ' = B (zeroOut Z σ) := by
      have hB' : IsFlipBound G lam B (fun x => max (h x) 0) := fun ρ x h1 h2 =>
        (hB ρ x h1 h2).trans (le_max_left _ _)
      have hle := abs_sub_zeroOut_le G hlam (fun x => le_max_right (h x) 0) hB' hp Z
      have hs : ∑ x ∈ Z, max (h x) 0 = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [hZ x hx, max_self]
      rw [hs, hzo] at hle
      exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)
    rw [hB0, mul_div_assoc]

end CritFPTAS.SCPositive

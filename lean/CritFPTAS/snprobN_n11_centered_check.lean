import CritFPTAS.SCProbDV

/-!
# snprob node `n11_centered_check` (CONSUMER-CHECKS: the (N11) centered composition check of HERBST)

Frozen statement: `CritFPTAS.SCProb.n11_centered_check` (`SCProbNodes.lean:434`); `may_assume`: none.
Design: `formalization/reports/SCPROB-design.md` §11.4 and §12.

Proof: `herbst` (`SCProbDV`) at `κ₁ := 0` (the hypothesis `hent` is `herbst`'s after
`0 * _ = 0`, `add_zero`) gives `(1 − 0·s) log E e^{sF} ≤ s·EF + κ₀ s²`, i.e.
`log E e^{sF} ≤ s·EF + κ₀ s²`.  Centering: `e^{s(F ω − EF)} = e^{sF ω}·e^{−s·EF}` (`mul_sub`,
`sub_eq_add_neg`, `Real.exp_add`), so `E e^{s(F−EF)} = E e^{sF} · e^{−s·EF}` (`Finset.sum_mul`), and
`log (E e^{sF} · e^{−s·EF}) = log E e^{sF} − s·EF` (`Real.log_mul`, `Real.log_exp`; `E e^{sF} > 0`
since some `pr ω > 0` because `Σ pr = 1`).

Reused (exact names): `CritFPTAS.SCProb.herbst` (`SCProbDV`); Mathlib `Real.exp_add`, `Real.exp_pos`,
`Real.log_mul`, `Real.log_exp`, `Finset.sum_mul`, `Finset.single_le_sum`, `Finset.sum_eq_zero`.
No new mathematics: this node checks that the centered (N11) bound is an instance of HERBST.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real

/-- A probability vector puts positive weight on some point, so `E_pr e^{sF} > 0`. -/
private theorem n11_centered_check_Z_pos {Ω : Type*} [Fintype Ω] (pr F : Ω → ℝ)
    (hpr : ∀ ω, 0 ≤ pr ω) (hpr1 : ∑ ω, pr ω = 1) (s : ℝ) :
    0 < ∑ ω, pr ω * Real.exp (s * F ω) := by
  obtain ⟨ω, hω⟩ : ∃ ω, 0 < pr ω := by
    by_contra hcon
    push Not at hcon
    have : ∑ ω, pr ω = 0 := sum_eq_zero fun ω _ => le_antisymm (hcon ω) (hpr ω)
    linarith
  exact lt_of_lt_of_le (mul_pos hω (Real.exp_pos _))
    (single_le_sum (fun ω _ => mul_nonneg (hpr ω) (Real.exp_pos _).le) (mem_univ ω))

/-- Centering: `E e^{s(F − m)} = E e^{sF} · e^{−s m}`. -/
private theorem n11_centered_check_center {Ω : Type*} [Fintype Ω] (pr F : Ω → ℝ) (s m : ℝ) :
    ∑ ω, pr ω * Real.exp (s * (F ω - m)) =
      (∑ ω, pr ω * Real.exp (s * F ω)) * Real.exp (-(s * m)) := by
  rw [sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sub, sub_eq_add_neg, Real.exp_add, mul_assoc]

/-- **(N11) composition check, centered case** (`herbst` at `κ₁ = 0`).
Source (`proof/levels.md:190`): "The centered log moment is at most C t^{-B}e^{-cr}m_R s² for every
real s, by integrating the entropy inequality." (Here `s ∈ [0, s₀]`; negative `s` via `−F`.) -/
theorem n11_centered_check {Ω : Type*} [Fintype Ω] (pr F : Ω → ℝ) (hpr : ∀ ω, 0 ≤ pr ω)
    (hpr1 : ∑ ω, pr ω = 1) {κ₀ s₀ : ℝ} (hκ₀ : 0 ≤ κ₀) (hs₀ : 0 < s₀)
    (hent : ∀ s, 0 < s → s ≤ s₀ →
      ∑ ω, pr ω * (s * F ω * Real.exp (s * F ω)) -
          (∑ ω, pr ω * Real.exp (s * F ω)) * Real.log (∑ ω, pr ω * Real.exp (s * F ω)) ≤
        s ^ 2 * (κ₀ * ∑ ω, pr ω * Real.exp (s * F ω)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s₀) :
    Real.log (∑ ω, pr ω * Real.exp (s * (F ω - ∑ ω', pr ω' * F ω'))) ≤ κ₀ * s ^ 2 := by
  have h := CritFPTAS.SCProb.herbst pr F hpr hpr1 (κ₁ := 0) hκ₀ le_rfl hs₀
    (fun s h1 h2 => by simpa using hent s h1 h2) hs0 hs
  rw [zero_mul, sub_zero, one_mul] at h
  rw [n11_centered_check_center pr F s,
    Real.log_mul (n11_centered_check_Z_pos pr F hpr hpr1 s).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  linarith

/-- Alias of `N.n11_centered_check` under the name requested by the prover task (same type,
verbatim the frozen statement `CritFPTAS.SCProb.n11_centered_check`). -/
theorem n11_centered_check_proof {Ω : Type*} [Fintype Ω] (pr F : Ω → ℝ) (hpr : ∀ ω, 0 ≤ pr ω)
    (hpr1 : ∑ ω, pr ω = 1) {κ₀ s₀ : ℝ} (hκ₀ : 0 ≤ κ₀) (hs₀ : 0 < s₀)
    (hent : ∀ s, 0 < s → s ≤ s₀ →
      ∑ ω, pr ω * (s * F ω * Real.exp (s * F ω)) -
          (∑ ω, pr ω * Real.exp (s * F ω)) * Real.log (∑ ω, pr ω * Real.exp (s * F ω)) ≤
        s ^ 2 * (κ₀ * ∑ ω, pr ω * Real.exp (s * F ω)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s₀) :
    Real.log (∑ ω, pr ω * Real.exp (s * (F ω - ∑ ω', pr ω' * F ω'))) ≤ κ₀ * s ^ 2 :=
  n11_centered_check pr F hpr hpr1 hκ₀ hs₀ hent hs0 hs

end CritFPTAS.SCProb.N

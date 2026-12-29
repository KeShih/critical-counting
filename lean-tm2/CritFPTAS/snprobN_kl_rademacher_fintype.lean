import CritFPTAS.SCProbDV

/-!
# snprob node `kl_rademacher_fintype` (review nit (d))

Frozen statement: `CritFPTAS.SCProb.kl_rademacher_fintype` (`SCProbNodes.lean:291`); `may_assume`:
none.  Design: `formalization/reports/SCPROB-design.md` §12.

Proof: the duality proof of `SCProb.kl_rademacher` (`SCProbDV.lean:287–335`) rerun with an arbitrary
`Fintype` index `ι` in place of `Fin n`.  Apply `dv_gibbs Q P G` with `P ≡ (1/2)^{|ι|}` (uniform law),
`Q = P·L` and the test `G x = Σ_i m_i sgn(x_i)`, where `m_i = E_Q sgn(x_i)`:
`E_Q G = Σ m_i²`, `KL(Q‖P) = E_P[L log L]`, and `E_P e^G = ∏_i cosh m_i ≤ exp(Σ m_i²/2)`
(`Fintype.prod_sum`, `Real.cosh_le_exp_half_sq`).  The only change from the `Fin n` proof is that
`Finset.prod_const` + `Finset.card_univ` produce `(2⁻¹)^{Fintype.card ι}` directly.

Reused: `CritFPTAS.SCProb.dv_gibbs`, `CritFPTAS.SCProb.kl`, `CritFPTAS.SCProb.sgn` (`SCProbDV`);
Mathlib `Fintype.prod_sum`, `Real.exp_sum`, `Real.cosh_eq`, `Real.cosh_pos`,
`Real.cosh_le_exp_half_sq`, `Real.log_prod`, `Real.log_le_log`, `Real.log_exp`,
`Finset.prod_mul_distrib`, `Finset.prod_const`, `Finset.card_univ`, `mul_div_cancel_left₀`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset

/-- **KL-RADEMACHER over an arbitrary finite index type** (review nit (d)).
Source (`G5-interp-v6-static-scores.md` §4.1): "Superadditivity of KL over the product law, with
the Bernoulli bound KL ≥ m²/2, gives E[L log L] ≥ Σ_i(τz_i)²/2". -/
theorem kl_rademacher_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (L : (ι → Bool) → ℝ) (hL : ∀ x, 0 ≤ L x)
    (hL1 : ∑ x, (2 : ℝ)⁻¹ ^ Fintype.card ι * L x = 1) :
    ∑ i, (∑ x, (2 : ℝ)⁻¹ ^ Fintype.card ι * L x * sgn (x i)) ^ 2 / 2 ≤
      ∑ x, (2 : ℝ)⁻¹ ^ Fintype.card ι * (L x * Real.log (L x)) := by
  set P : (ι → Bool) → ℝ := fun _ => (2 : ℝ)⁻¹ ^ Fintype.card ι with hP
  set Q : (ι → Bool) → ℝ := fun x => (2 : ℝ)⁻¹ ^ Fintype.card ι * L x with hQ
  set m : ι → ℝ := fun i => ∑ x, (2 : ℝ)⁻¹ ^ Fintype.card ι * L x * sgn (x i) with hm
  have hP0 : ∀ x, 0 ≤ P x := fun x => by positivity
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => mul_nonneg (by positivity) (hL x)
  have hac : ∀ x, P x = 0 → Q x = 0 := fun x h => by
    exfalso; simp only [hP] at h
    exact (pow_ne_zero (Fintype.card ι) (by norm_num : (2 : ℝ)⁻¹ ≠ 0)) h
  have hdv := dv_gibbs Q P (fun x => ∑ i, m i * sgn (x i)) hQ0 hL1 hP0 hac
  -- `E_Q G = Σ m_i²`
  have e1 : ∑ x, Q x * ∑ i, m i * sgn (x i) = ∑ i, m i ^ 2 := by
    have hmi : ∀ i, ∑ x, Q x * sgn (x i) = m i := fun i => rfl
    calc ∑ x, Q x * ∑ i, m i * sgn (x i) = ∑ i, m i * ∑ x, Q x * sgn (x i) := by
          simp only [mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
      _ = ∑ i, m i ^ 2 := sum_congr rfl fun i _ => by rw [hmi, sq]
  -- `KL(Q‖P) = E_P[L log L]`
  have e2 : kl Q P = ∑ x, (2 : ℝ)⁻¹ ^ Fintype.card ι * (L x * Real.log (L x)) := by
    simp only [kl]
    refine sum_congr rfl fun x _ => ?_
    simp only [hQ, hP]
    rw [mul_div_cancel_left₀ _ (pow_ne_zero (Fintype.card ι) (by norm_num : (2 : ℝ)⁻¹ ≠ 0))]
    ring
  -- `log E_P e^G ≤ Σ m_i²/2`
  have e3 : Real.log (∑ x, P x * Real.exp (∑ i, m i * sgn (x i))) ≤ ∑ i, m i ^ 2 / 2 := by
    have hfac : ∑ x, P x * Real.exp (∑ i, m i * sgn (x i)) =
        ∏ i, Real.cosh (m i) := by
      have : ∀ x : ι → Bool, P x * Real.exp (∑ i, m i * sgn (x i)) =
          ∏ i, ((2 : ℝ)⁻¹ * Real.exp (m i * sgn (x i))) := by
        intro x
        rw [prod_mul_distrib, prod_const, card_univ, Real.exp_sum]
      simp only [this]
      rw [← Fintype.prod_sum (fun i (b : Bool) => (2 : ℝ)⁻¹ * Real.exp (m i * sgn b))]
      refine prod_congr rfl fun i _ => ?_
      simp [sgn, Real.cosh_eq]; ring
    rw [hfac]
    have hpos : ∀ i, 0 < Real.cosh (m i) := fun i => Real.cosh_pos _
    rw [Real.log_prod (fun i _ => (hpos i).ne')]
    refine sum_le_sum fun i _ => ?_
    have := Real.cosh_le_exp_half_sq (m i)
    calc Real.log (Real.cosh (m i)) ≤ Real.log (Real.exp (m i ^ 2 / 2)) :=
          Real.log_le_log (hpos i) this
      _ = m i ^ 2 / 2 := Real.log_exp _
  rw [e1, e2] at hdv
  have : ∑ i, m i ^ 2 / 2 = ∑ i, m i ^ 2 - ∑ i, m i ^ 2 / 2 := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  simp only [hm] at this e3 hdv ⊢
  linarith

/-- Alias of `N.kl_rademacher_fintype` under the name requested by the prover workflow (same type,
the frozen statement `SCProbNodes.lean:291` verbatim). -/
theorem kl_rademacher_fintype_proof {ι : Type*} [Fintype ι] [DecidableEq ι] (L : (ι → Bool) → ℝ) (hL : ∀ x, 0 ≤ L x)
    (hL1 : ∑ x, (2 : ℝ)⁻¹ ^ Fintype.card ι * L x = 1) :
    ∑ i, (∑ x, (2 : ℝ)⁻¹ ^ Fintype.card ι * L x * sgn (x i)) ^ 2 / 2 ≤
      ∑ x, (2 : ℝ)⁻¹ ^ Fintype.card ι * (L x * Real.log (L x)) :=
  kl_rademacher_fintype L hL hL1

end CritFPTAS.SCProb.N

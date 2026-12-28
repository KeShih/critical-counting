import CritFPTAS.SCProbDV

/-!
# snprob node `n14_check` (CONSUMER-CHECKS: the (N14) consequence, via `dv_gibbs`)

Frozen statement: `CritFPTAS.SCProb.n14_check` (`SCProbNodes.lean:410`); `may_assume`: none.
Design: `formalization/reports/SCPROB-design.md` §11.4 and §12.

Proof (source `proof/levels.md:213–215`: "expand the exponential of the count at e^{cr}/2 over all
subsets, then use entropy duality"): put `θ = θ₀/2`, `a = e^θ − 1 ≥ 0` and `N ω = #{m | X m ω}`.
1. Subset expansion: `e^{θ N ω} = (a + 1)^{N ω} = Σ_{I ⊆ S(ω)} a^{|I|}
   = Σ_{I : Finset ι} a^{|I|} 𝟙[∀ m ∈ I, X m ω]` (`Real.exp_nat_mul`,
   `Finset.sum_pow_mul_eq_add_pow`, `Finset.sum_filter`).
2. Swap sums and use `hall I`: `E_μ e^{θN} ≤ Σ_I (a e^{−θ₀})^{|I|} = (1 + a e^{−θ₀})^{|ι|}`
   (`Finset.sum_comm`, `Fintype.sum_pow_mul_eq_add_pow`).
3. `a e^{−θ₀} ≤ e^θ e^{−θ₀} = e^{−θ₀/2}` and `(1 + x)^n ≤ e^{n x}` (`Real.add_one_le_exp`,
   `pow_le_pow_left₀`, `Real.exp_nat_mul`), so `log E_μ e^{θN} ≤ |ι| e^{−θ₀/2}`.
4. Entropy duality `dv_gibbs ν μ (θ·N)`: `θ E_ν N ≤ KL(ν‖μ) + |ι| e^{−θ₀/2}`; divide by `θ`.

Reused (exact names): `CritFPTAS.SCProb.kl`, `CritFPTAS.SCProb.dv_gibbs` (`SCProbDV`); Mathlib
`Real.exp_nat_mul`, `Finset.sum_pow_mul_eq_add_pow`, `Fintype.sum_pow_mul_eq_add_pow`,
`Finset.sum_filter`, `Finset.sum_comm`, `Finset.mul_sum`, `Real.add_one_le_exp`, `pow_le_pow_left₀`,
`Real.log_le_log`, `Real.log_exp`, `Real.exp_add`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCProb.N

/-- Subset expansion of `e^{θN}`: `exp (θ·#S) = Σ_{I} (e^θ − 1)^{|I|} 𝟙[I ⊆ S]`, with
`S = {m | X m ω}` written as `∀ m ∈ I, X m ω = true`. -/
theorem n14_check_expand {Ω : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → Bool) (θ : ℝ) (ω : Ω) :
    Real.exp (θ * ((univ.filter fun m => X m ω = true).card : ℝ)) =
      ∑ I : Finset ι, (Real.exp θ - 1) ^ I.card *
        (if ∀ m ∈ I, X m ω = true then (1 : ℝ) else 0) := by
  set S := univ.filter fun m => X m ω = true with hS
  have h1 : Real.exp (θ * (S.card : ℝ)) = ((Real.exp θ - 1) + 1) ^ S.card := by
    rw [mul_comm, Real.exp_nat_mul]; ring_nf
  rw [h1, ← Finset.sum_pow_mul_eq_add_pow]
  simp only [one_pow, mul_one, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext I
  simp [hS, Finset.mem_powerset, Finset.subset_iff]

/-- The moment bound: `E_μ e^{(θ₀/2)N} ≤ (1 + (e^{θ₀/2} − 1)e^{−θ₀})^{|ι|}`. -/
theorem n14_check_moment {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → Ω → Bool) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hall : ∀ I : Finset ι,
      ∑ ω ∈ univ.filter (fun ω => ∀ m ∈ I, X m ω = true), μ ω ≤ Real.exp (-(θ₀ * I.card))) :
    ∑ ω, μ ω * Real.exp (θ₀ / 2 * ((univ.filter fun m => X m ω = true).card : ℝ)) ≤
      ((Real.exp (θ₀ / 2) - 1) * Real.exp (-θ₀) + 1) ^ Fintype.card ι := by
  set a : ℝ := Real.exp (θ₀ / 2) - 1 with ha
  have ha0 : 0 ≤ a := by
    have := Real.add_one_le_exp (θ₀ / 2)
    rw [ha]; linarith
  simp_rw [n14_check_expand X (θ₀ / 2), Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_pow_mul_eq_add_pow ι (a * Real.exp (-θ₀)) 1]
  simp only [one_pow, mul_one]
  refine Finset.sum_le_sum fun I _ => ?_
  have hswap : ∑ ω, μ ω * (a ^ I.card * (if ∀ m ∈ I, X m ω = true then (1 : ℝ) else 0)) =
      a ^ I.card * ∑ ω ∈ univ.filter (fun ω => ∀ m ∈ I, X m ω = true), μ ω := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  rw [hswap, mul_pow]
  have hpow : Real.exp (-θ₀) ^ I.card = Real.exp (-(θ₀ * I.card)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hpow]
  exact mul_le_mul_of_nonneg_left (hall I) (pow_nonneg ha0 _)

/-- node `n14_check` (`may_assume`: none).
**(N14) consequence, composition check** (subset expansion of `e^{θN}` + `dv_gibbs`): if under
`μ` every fixed set `I` of candidates consists entirely of unretained marks with probability at
most `exp(−θ₀|I|)`, then the expected number of unretained marks under any `ν ≪ μ` is at most
`(2/θ₀)(KL(ν‖μ) + |candidates| e^{−θ₀/2})`.
Source (`proof/levels.md:213–215`): "the probability that **all** these labels are unretained
marks is at most exp(−e^{cr}|I|) … In particular on any fixed set of at most C e^{Cr} Z candidates,
the expected number of unretained marks under ν is at most C e^{−cr}H. To see this expand the
exponential of the count at e^{cr}/2 over all subsets, then use entropy duality." -/
theorem n14_check {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hν : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1) (hac : ∀ ω, μ ω = 0 → ν ω = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → Ω → Bool) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hall : ∀ I : Finset ι,
      ∑ ω ∈ univ.filter (fun ω => ∀ m ∈ I, X m ω = true), μ ω ≤ Real.exp (-(θ₀ * I.card))) :
    ∑ ω, ν ω * ((univ.filter fun m => X m ω = true).card : ℝ) ≤
      2 / θ₀ * (kl ν μ + Fintype.card ι * Real.exp (-(θ₀ / 2))) := by
  set N : Ω → ℝ := fun ω => ((univ.filter fun m => X m ω = true).card : ℝ) with hN
  set M : ℝ := ∑ ω, μ ω * Real.exp (θ₀ / 2 * N ω) with hM
  -- the log moment bound `log E_μ e^{(θ₀/2)N} ≤ |ι| e^{−θ₀/2}`
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (Real.exp_pos _).le
  have hlogM : Real.log M ≤ Fintype.card ι * Real.exp (-(θ₀ / 2)) := by
    have hb : (Real.exp (θ₀ / 2) - 1) * Real.exp (-θ₀) ≤ Real.exp (-(θ₀ / 2)) := by
      have he : Real.exp (θ₀ / 2) * Real.exp (-θ₀) = Real.exp (-(θ₀ / 2)) := by
        rw [← Real.exp_add]; ring_nf
      have := Real.exp_pos (-θ₀)
      nlinarith
    have hMle : M ≤ Real.exp (Fintype.card ι * Real.exp (-(θ₀ / 2))) := by
      have hc0 : 0 ≤ (Real.exp (θ₀ / 2) - 1) * Real.exp (-θ₀) + 1 := by
        have := Real.add_one_le_exp (θ₀ / 2)
        have := Real.exp_pos (-θ₀)
        have : 0 ≤ Real.exp (θ₀ / 2) - 1 := by linarith
        positivity
      calc M ≤ ((Real.exp (θ₀ / 2) - 1) * Real.exp (-θ₀) + 1) ^ Fintype.card ι :=
            n14_check_moment μ hμ X hθ₀ hall
        _ ≤ (Real.exp (Real.exp (-(θ₀ / 2)))) ^ Fintype.card ι := by
            refine pow_le_pow_left₀ hc0 ?_ _
            have := Real.add_one_le_exp (Real.exp (-(θ₀ / 2)))
            linarith
        _ = Real.exp (Fintype.card ι * Real.exp (-(θ₀ / 2))) := (Real.exp_nat_mul _ _).symm
    rcases hM0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; positivity
    · calc Real.log M ≤ Real.log (Real.exp (Fintype.card ι * Real.exp (-(θ₀ / 2)))) :=
            Real.log_le_log hpos hMle
        _ = Fintype.card ι * Real.exp (-(θ₀ / 2)) := Real.log_exp _
  -- entropy duality at `F = (θ₀/2) N`
  have hdv := CritFPTAS.SCProb.dv_gibbs ν μ (fun ω => θ₀ / 2 * N ω) hν hν1 hμ hac
  have hlin : ∑ ω, ν ω * (θ₀ / 2 * N ω) = θ₀ / 2 * ∑ ω, ν ω * N ω := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
  rw [hlin] at hdv
  have hkey : θ₀ / 2 * ∑ ω, ν ω * N ω ≤ kl ν μ + Fintype.card ι * Real.exp (-(θ₀ / 2)) := by
    have hdv' : θ₀ / 2 * ∑ ω, ν ω * N ω ≤ kl ν μ + Real.log M := hdv
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ₀]
  linarith

/-- The node theorem under the name requested by the proving workflow (same type, verbatim). -/
theorem n14_check_proof {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hν : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1) (hac : ∀ ω, μ ω = 0 → ν ω = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → Ω → Bool) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hall : ∀ I : Finset ι,
      ∑ ω ∈ univ.filter (fun ω => ∀ m ∈ I, X m ω = true), μ ω ≤ Real.exp (-(θ₀ * I.card))) :
    ∑ ω, ν ω * ((univ.filter fun m => X m ω = true).card : ℝ) ≤
      2 / θ₀ * (kl ν μ + Fintype.card ι * Real.exp (-(θ₀ / 2))) :=
  n14_check μ ν hμ hν hν1 hac X hθ₀ hall

end CritFPTAS.SCProb.N

import CritFPTAS.SCPositiveSplit
import CritFPTAS.SCPositiveBasic

/-!
# SC-POSITIVE node `[NL-CHAIN]` from `[NL-CSTEP]`, `[CLOCK]`, `[NL-ZERO]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node table §14.1, hint §14.2,
composition §13.3). Proves
`nl_chain_proof : PosNLCStepStmt → PosClockStmt → PosNLZeroStmt → PosNLChainStmt d`.
AI work, not human-reviewed.

Source (positive.md §5): "Put `v=U^τh`, and use independent exponential reveal times with rates
`ρ_x` … They are independent of all spins. … The spins of rate zero need not be revealed, since the
remaining restrictions of `B` are constant by connectivity of feasible flips. … By the entropy chain
rule for the random reveal order, `log E_μe^{B−E_μB}=KL(μ‖ν) ≤ C∫_0^∞Σ_xρ_xEa_t(x)²dt`."

Proof. Put `μ = hcMu G λ`, `ν = tilt μ B` and `F = condKLE μ ν` (a set function of the unrevealed
set).
* `ν ≥ 0`, `Σν = 1` and `ν = 0 → μ = 0` (`Σμe^B > 0` since `Σμ = 1`).
* `KL(μ‖ν) = F(V)`: at `J = V` the fiber is everything and both masses are `1`
  (`nlChain_kl_eq_condKLE`).
* `F` increases along `J`: by `[NL-CSTEP]`, `F J − F (J − x) = Σ_σ μ σ · bernKL(…)`, and each
  `bernKL` with `μ σ > 0` is `≥ 0` by Gibbs on both halves of the fiber (`nlChain_bernKL_nonneg`,
  from `SCProb.mul_log_div_ge`, i.e. `Real.log_le_sub_one_of_pos`).
* `F {ρ = 0} = 0` by `[NL-ZERO]`: `ρ_x = 0 ⇒ h_x = 0` from `0 < h_x → 0 < ρ_x` and `h ≥ 0`.
* `[CLOCK]` with this `F` gives `ofReal (F V − F{ρ=0}) ≤ ∫⁻_{t>0} ofReal (Σ_xρ_xΣ_{J∋x}revealP·(F J −
  F(J−x)))`, and by `[NL-CSTEP]` again the integrand is exactly `klCondInt μ ν ρ t`.

Reused: `hcMu_nonneg`, `hcMu_sum_one` (`SCPositiveBasic`), `SCProb.mul_log_div_ge`,
`SCProb.kl`, `SCProb.tilt` (`SCProbDV`), `condKLE`, `condKL`, `fiberOff`, `condOcc`, `bernKL`,
`klCondInt`, `IsFlipBound` (`SCPositiveDefs`/`SCPositiveSplit`); Mathlib
`Finset.sum_filter_add_sum_filter_not`, `Finset.filter_filter`, `Finset.single_le_sum`,
`Finset.sum_eq_zero_iff_of_nonneg`, `Finset.sum_le_sum_of_subset_of_nonneg`. Helper names carry
the prefix `nlChain_` (the assembly imports all proof files together).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset MeasureTheory

section nlchain_aux

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Gibbs for one Bernoulli pair given by sub-masses: `bernKL (a/A) (b/B') ≥ 0` when `0 ≤ a ≤ A`,
`0 ≤ b ≤ B'`, `A, B' > 0` and both halves are absolutely continuous (`b = 0 → a = 0`,
`B' − b = 0 → A − a = 0`). -/
lemma nlChain_bernKL_nonneg {a A b B' : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) (hb : 0 ≤ b)
    (hbB : b ≤ B') (hA : 0 < A) (hB : 0 < B') (hac1 : b = 0 → a = 0)
    (hac2 : B' - b = 0 → A - a = 0) : 0 ≤ bernKL (a / A) (b / B') := by
  have hp0 : 0 ≤ a / A := div_nonneg ha hA.le
  have hq0 : 0 ≤ b / B' := div_nonneg hb hB.le
  have h1p : 1 - a / A = (A - a) / A := by field_simp
  have h1q : 1 - b / B' = (B' - b) / B' := by field_simp
  have hp1 : 0 ≤ 1 - a / A := by rw [h1p]; exact div_nonneg (by linarith) hA.le
  have hq1 : 0 ≤ 1 - b / B' := by rw [h1q]; exact div_nonneg (by linarith) hB.le
  have hac1' : b / B' = 0 → a / A = 0 := fun h => by
    rcases div_eq_zero_iff.1 h with h | h
    · rw [hac1 h, zero_div]
    · exact absurd h hB.ne'
  have hac2' : 1 - b / B' = 0 → 1 - a / A = 0 := fun h => by
    rw [h1q] at h
    rw [h1p]
    rcases div_eq_zero_iff.1 h with h | h
    · rw [hac2 h, zero_div]
    · exact absurd h hB.ne'
  have e1 := SCProb.mul_log_div_ge hp0 hq0 hac1'
  have e2 := SCProb.mul_log_div_ge hp1 hq1 hac2'
  unfold bernKL
  linarith

/-- The conditional Bernoulli relative entropy at a configuration of positive `μ`-mass is
nonnegative when `μ ≪ ν` (`ν σ = 0 → μ σ = 0`). -/
lemma nlChain_condOcc_bernKL_nonneg (μ ν : (V → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ)
    (hν : ∀ σ, 0 ≤ ν σ) (hac : ∀ σ, ν σ = 0 → μ σ = 0) (J : Finset V) (x : V)
    (σ : V → Bool) (hσ : 0 < μ σ) :
    0 ≤ bernKL (condOcc μ J x σ) (condOcc ν J x σ) := by
  unfold condOcc
  set S := univ.filter (fun σ' : V → Bool => ∀ y, y ∉ J → σ' y = σ y) with hS
  have hT : univ.filter (fun σ' : V → Bool => (∀ y, y ∉ J → σ' y = σ y) ∧ σ' x = true) =
      S.filter (fun σ' => σ' x = true) := by
    rw [hS, Finset.filter_filter]
  rw [hT]
  have hsplit : ∀ f : (V → Bool) → ℝ, ∑ σ' ∈ S, f σ' =
      ∑ σ' ∈ S.filter (fun σ' => σ' x = true), f σ' +
        ∑ σ' ∈ S.filter (fun σ' => ¬ σ' x = true), f σ' :=
    fun f => (Finset.sum_filter_add_sum_filter_not S _ f).symm
  have hσS : σ ∈ S := by
    rw [hS, mem_filter]; exact ⟨mem_univ _, fun y _ => rfl⟩
  have hνσ : 0 < ν σ := lt_of_le_of_ne (hν σ) (fun h => hσ.ne' (hac σ h.symm))
  have hA : 0 < ∑ σ' ∈ S, μ σ' :=
    lt_of_lt_of_le hσ (single_le_sum (f := μ) (fun i _ => hμ i) hσS)
  have hB : 0 < ∑ σ' ∈ S, ν σ' :=
    lt_of_lt_of_le hνσ (single_le_sum (f := ν) (fun i _ => hν i) hσS)
  have hrest : ∀ f : (V → Bool) → ℝ,
      ∑ σ' ∈ S, f σ' - ∑ σ' ∈ S.filter (fun σ' => σ' x = true), f σ' =
        ∑ σ' ∈ S.filter (fun σ' => ¬ σ' x = true), f σ' := fun f => by
    rw [hsplit f]; ring
  apply nlChain_bernKL_nonneg
  · exact sum_nonneg fun i _ => hμ i
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hμ i)
  · exact sum_nonneg fun i _ => hν i
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hν i)
  · exact hA
  · exact hB
  · intro h0
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => hν i)] at h0
    exact sum_eq_zero fun i hi => hac i (h0 i hi)
  · intro h0
    rw [hrest ν] at h0
    rw [hrest μ]
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => hν i)] at h0
    exact sum_eq_zero fun i hi => hac i (h0 i hi)

/-- `KL(μ‖ν) = condKLE μ ν univ` for two probability vectors (one fiber, both masses `1`). -/
lemma nlChain_kl_eq_condKLE (μ ν : (V → Bool) → ℝ) (hμ1 : ∑ σ, μ σ = 1) (hν1 : ∑ σ, ν σ = 1) :
    SCProb.kl μ ν = condKLE μ ν univ := by
  have hfib : ∀ σ : V → Bool, fiberOff (univ : Finset V) σ = univ := fun σ => by
    unfold fiberOff; ext σ'; simp
  have hck : ∀ σ, condKL μ ν univ σ = SCProb.kl μ ν := fun σ => by
    unfold condKL SCProb.kl
    rw [hfib σ, hμ1, hν1]
    simp only [div_one]
  unfold condKLE
  simp only [hck]
  rw [← sum_mul, hμ1, one_mul]

end nlchain_aux

/-- **[NL-CHAIN] from [NL-CSTEP], [CLOCK], [NL-ZERO]** (positive.md §5: "use independent
exponential reveal times with rates `ρ_x` … The spins of rate zero need not be revealed, since the
remaining restrictions of `B` are constant by connectivity of feasible flips. … By the entropy chain
rule for the random reveal order, `log E_μe^{B−E_μB}=KL(μ‖ν) ≤ C∫_0^∞Σ_xρ_xEa_t(x)²dt`"; here the
chain rule itself, with the conditional Bernoulli entropies). -/
theorem nl_chain_proof {d : ℕ} (hd : 2 ≤ d) (h_nl_cstep : PosNLCStepStmt)
    (h_clock : PosClockStmt) (h_nl_zero : PosNLZeroStmt) : PosNLChainStmt d := by
  intro V _ _ G _ lam hlam B h ρ hh hB hρ hρh
  set μ : (V → Bool) → ℝ := SCProb.hcMu G lam with hμdef
  set ν : (V → Bool) → ℝ := SCProb.tilt μ B with hνdef
  have hμ0 : ∀ σ, 0 ≤ μ σ := fun σ => hcMu_nonneg G hlam σ
  have hμ1 : ∑ σ, μ σ = 1 := hcMu_sum_one G hlam
  -- the normalizer `Σ μ e^B` is positive
  have hZ : 0 < ∑ ω, μ ω * Real.exp (B ω) := by
    obtain ⟨ω, hω⟩ : ∃ ω, 0 < μ ω := by
      by_contra hcon
      push Not at hcon
      have : ∑ ω, μ ω ≤ 0 := Finset.sum_nonpos fun ω _ => hcon ω
      linarith
    exact lt_of_lt_of_le (mul_pos hω (Real.exp_pos _))
      (Finset.single_le_sum (f := fun ω => μ ω * Real.exp (B ω))
        (fun ω _ => mul_nonneg (hμ0 ω) (Real.exp_pos _).le) (mem_univ ω))
  have hν0 : ∀ σ, 0 ≤ ν σ := fun σ =>
    div_nonneg (mul_nonneg (hμ0 σ) (Real.exp_pos _).le) hZ.le
  have hν1 : ∑ σ, ν σ = 1 := by
    simp only [hνdef, SCProb.tilt]
    rw [← Finset.sum_div, div_self hZ.ne']
  have hac : ∀ σ, ν σ = 0 → μ σ = 0 := fun σ h0 => by
    simp only [hνdef, SCProb.tilt] at h0
    rcases div_eq_zero_iff.1 h0 with h1 | h1
    · exact (mul_eq_zero.1 h1).resolve_right (Real.exp_pos _).ne'
    · exact absurd h1 hZ.ne'
  -- the chain-rule step, specialised
  have hstep : ∀ (J : Finset V) (x : V), x ∈ J →
      condKLE μ ν J - condKLE μ ν (J.erase x) =
        ∑ σ, μ σ * bernKL (condOcc μ J x σ) (condOcc ν J x σ) := fun J x hx => by
    rw [h_nl_cstep V μ ν hμ0 hν0 hac J x hx]; ring
  -- monotonicity of `F = condKLE μ ν`
  have hmono : ∀ (J : Finset V) (x : V), x ∈ J → condKLE μ ν (J.erase x) ≤ condKLE μ ν J := by
    intro J x hx
    have hnn : 0 ≤ ∑ σ, μ σ * bernKL (condOcc μ J x σ) (condOcc ν J x σ) := by
      refine Finset.sum_nonneg fun σ _ => ?_
      rcases (hμ0 σ).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
      · exact mul_nonneg hpos.le
          (nlChain_condOcc_bernKL_nonneg μ ν hμ0 hν0 hac J x σ hpos)
    linarith [hstep J x hx]
  -- `F {ρ = 0} = 0` by [NL-ZERO]
  have hzero : condKLE μ ν (univ.filter (fun x => ρ x = 0)) = 0 := by
    refine h_nl_zero V G lam hlam B h hB _ fun x hx => ?_
    have hx0 : ρ x = 0 := (mem_filter.1 hx).2
    rcases (hh x).eq_or_lt with h0 | hpos
    · exact h0.symm
    · exact absurd hx0 (hρh x hpos).ne'
  -- `KL(μ‖ν) = F univ`
  have hkl : SCProb.kl μ ν = condKLE μ ν univ := nlChain_kl_eq_condKLE μ ν hμ1 hν1
  -- the [CLOCK] integrand is `klCondInt`
  have hint : ∀ t : ℝ,
      (∑ x, ρ x * ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J),
        revealP ρ t J * (condKLE μ ν J - condKLE μ ν (J.erase x))) = klCondInt μ ν ρ t := by
    intro t
    unfold klCondInt
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [hstep J x (mem_filter.1 hJ).2]
  have hclk := h_clock V ρ hρ (condKLE μ ν) hmono
  rw [hzero, sub_zero, ← hkl] at hclk
  refine hclk.trans (le_of_eq ?_)
  congr 1
  funext t
  rw [hint t]

end CritFPTAS.SCPositive

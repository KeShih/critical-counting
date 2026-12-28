import CritFPTAS.SCCutsP2Defs
import CritFPTAS.SCLargeBasic

/-!
# CUTS-P2 node `logmgf_split3`: proof (`logmgf_split3_proof`, type `LogMGFSplit3Stmt`)

Graph-free three-way log-MGF combination via Cauchy–Schwarz and deterministic shift
(`proof/cuts.md:20,89,268`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsP2.N

open CritFPTAS.SCCutsP2

private lemma logE_mono_supp {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) {F F' : Ω → ℝ}
    (h : ∀ ω, 0 < μ ω → F ω ≤ F' ω) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ Real.log (∑ ω, μ ω * Real.exp (F' ω)) := by
  refine Real.log_le_log (SCLarge.sum_mu_exp_pos hμ hμ1 F) (Finset.sum_le_sum fun ω _ => ?_)
  rcases (hμ ω).eq_or_lt with h0 | hpos
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h ω hpos)) hpos.le

private lemma logE_add_const {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (F : Ω → ℝ) (a : ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (F ω + a)) = Real.log (∑ ω, μ ω * Real.exp (F ω)) + a := by
  have hsum : ∑ ω, μ ω * Real.exp (F ω + a) =
      (∑ ω, μ ω * Real.exp (F ω)) * Real.exp a := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Real.exp_add]; ring
  rw [hsum, Real.log_mul (SCLarge.sum_mu_exp_pos hμ hμ1 F).ne' (Real.exp_pos a).ne', Real.log_exp]

/-- Graph-free three-way log-MGF combination via Cauchy–Schwarz and shift (`proof/cuts.md:20,89,268`). -/
theorem logmgf_split3_proof : LogMGFSplit3Stmt := by
  intro Ω _ μ hμ hμ1 A B D c1 c2 C1 C2 Cd Bval hc1 hc2 hC1 hC2 hCd hBval hA0 hB0 hA hB hD
  set c : ℝ := min c1 c2 / 2 with hcdef
  have hc0 : 0 < c := by dsimp [c]; positivity
  have h2c1 : 2 * c ≤ c1 := by dsimp [c]; linarith [min_le_left c1 c2]
  have h2c2 : 2 * c ≤ c2 := by dsimp [c]; linarith [min_le_right c1 c2]
  have hstep1 : Real.log (∑ ω, μ ω * Real.exp (c * (A ω + B ω + D ω))) ≤
      Real.log (∑ ω, μ ω * Real.exp ((c * A ω + c * B ω) + c * Cd * Bval)) := by
    refine logE_mono_supp hμ hμ1 fun ω hω => ?_
    have hDω := hD ω hω
    have hmul : c * D ω ≤ c * (Cd * Bval) := mul_le_mul_of_nonneg_left hDω hc0.le
    linarith
  rw [logE_add_const hμ hμ1] at hstep1
  have hcs := SCLarge.logE_add_half hμ hμ1 (fun ω => c * A ω) (fun ω => c * B ω)
  have hA' : Real.log (∑ ω, μ ω * Real.exp (2 * (c * A ω))) ≤ C1 * Bval := by
    refine (logE_mono_supp hμ hμ1 fun ω _ => ?_).trans hA
    have : 2 * (c * A ω) = (2 * c) * A ω := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h2c1 (hA0 ω)
  have hB' : Real.log (∑ ω, μ ω * Real.exp (2 * (c * B ω))) ≤ C2 * Bval := by
    refine (logE_mono_supp hμ hμ1 fun ω _ => ?_).trans hB
    have : 2 * (c * B ω) = (2 * c) * B ω := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h2c2 (hB0 ω)
  linarith

end CritFPTAS.SCCutsP2.N

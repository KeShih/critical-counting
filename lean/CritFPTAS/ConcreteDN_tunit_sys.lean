import CritFPTAS.ConcreteDDefs

/-! # ConcreteD node proof: `tunit_sys` (`stops.md:15`)

The forecast `fcCut` is a conditional expectation of an indicator under the critical law, hence in
`[0, 1]` (the argument of the sorry-free `SCLevelsBasic.fcCut_mem`, not imported: its module is not in the
root). -/

namespace CritFPTAS.ConcreteD.N

open Finset

theorem condE_mem01 {V : Type} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ)
    (hμ : ∀ σ, 0 ≤ μ σ) (B : Finset V) (f : (V → Bool) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) (hf1 : ∀ σ, f σ ≤ 1)
    (σ : V → Bool) : 0 ≤ SCCutsPre.condE μ B f σ ∧ SCCutsPre.condE μ B f σ ≤ 1 := by
  unfold SCCutsPre.condE
  have hnum0 : 0 ≤ ∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0) :=
    sum_nonneg fun τ _ => by split_ifs <;> [exact mul_nonneg (hμ τ) (hf0 τ); exact le_rfl]
  have hden0 : 0 ≤ ∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ else 0) :=
    sum_nonneg fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]
  have hle : ∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0) ≤
      ∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ else 0) :=
    sum_le_sum fun τ _ => by
      split_ifs
      · calc μ τ * f τ ≤ μ τ * 1 := mul_le_mul_of_nonneg_left (hf1 τ) (hμ τ)
          _ = μ τ := mul_one _
      · exact le_rfl
  exact ⟨div_nonneg hnum0 hden0, div_le_one_of_le₀ hle hden0⟩

theorem fcCut_mem01 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (a : V) (T : SCCutsPre.Cut V d) (σ : V → Bool) :
    0 ≤ SCLevels.fcCut G d a T σ ∧ SCLevels.fcCut G d a T σ ≤ 1 := by
  unfold SCLevels.fcCut
  exact condE_mem01 _ (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).1 _ _
    (fun τ => by unfold SCCutsPre.occB; split_ifs <;> norm_num)
    (fun τ => by unfold SCCutsPre.occB; split_ifs <;> norm_num) _

/-- The descendant forecasts are probabilities. -/
theorem tunit_sys_proof {d : ℕ} (hd : 2 ≤ d) : TUnitSysStmt d := by
  intro V _ _ G _ v N Cm Cp M Nst src y r σ
  exact fcCut_mem01 G hd _ _ _

end CritFPTAS.ConcreteD.N

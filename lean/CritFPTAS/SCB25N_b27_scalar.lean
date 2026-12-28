import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `b27_scalar` (`proof/combination.md:44`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset

/-- Proof of node `b27_scalar` (`proof/combination.md:44`). -/
theorem b27_scalar_proof {ρ₀ C0 CU ξ₂ : ℝ} (hρ₀ : 0 < ρ₀) (hC0 : 0 ≤ C0) (hCU : 0 ≤ CU)
    (hξ₂ : 0 < ξ₂) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
      ∀ {Site Shp : Type*} [Fintype Site] [Fintype Shp]
        (kσ : Shp → ℕ) (hk : ∀ σ, 1 ≤ kσ σ)
        (qScal : Site → ℝ) (hq0 : ∀ i, 0 ≤ qScal i)
        (uσ : Shp → Site → ℝ) (huσ : ∀ σ i, 0 ≤ uσ σ i)
        (Bσ : Shp → ℝ) (hB0 : ∀ σ, 0 ≤ Bσ σ) (E : ℝ),
        0 ≤ E →
        (∀ i, qScal i ≤ ∑ σ, ρ ^ kσ σ * uσ σ i) →
        (∀ σ, ∑ i, uσ σ i ^ 2 ≤ Bσ σ ^ 2 * (CU * E)) →
        (∑ σ, ρ₀ ^ kσ σ * Bσ σ ≤ C0) →
        ∑ i, qScal i ^ 2 ≤ ξ₂ * E := by
  have hden : 0 < C0 * Real.sqrt CU + 1 := by positivity
  set r := min 1 (Real.sqrt ξ₂ / (C0 * Real.sqrt CU + 1)) with hrdef
  have hr_pos : 0 < r := lt_min one_pos (div_pos (Real.sqrt_pos.mpr hξ₂) hden)
  have hr_le1 : r ≤ 1 := min_le_left _ _
  set ρ := r * ρ₀ with hρdef
  have hρ_pos : 0 < ρ := mul_pos hr_pos hρ₀
  have hρ_le : ρ ≤ ρ₀ := by nlinarith
  refine ⟨ρ, hρ_pos, hρ_le, ?_⟩
  intro Site Shp _ _ kσ hk qScal hq0 uσ huσ Bσ hB0 E hE hsum hU7 hcnt
  have hrpow : ∀ σ, ρ ^ kσ σ ≤ r * ρ₀ ^ kσ σ := fun σ => by
    have hpow : r ^ kσ σ ≤ r := by
      have : r ^ kσ σ ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_le1 (hk σ)
      simpa using this
    rw [hρdef, mul_pow]
    exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hρ₀.le _)
  have hCUE : 0 ≤ CU * E := mul_nonneg hCU hE
  have hmink : ∑ i, (∑ σ, ρ ^ kσ σ * uσ σ i) ^ 2 ≤
      (∑ σ, ρ ^ kσ σ * Bσ σ * Real.sqrt (CU * E)) ^ 2 := by
    refine SCGen.minkowski_sum Finset.univ (fun σ i => ρ ^ kσ σ * uσ σ i)
      (fun σ => ρ ^ kσ σ * Bσ σ * Real.sqrt (CU * E))
      (fun σ _ => mul_nonneg (mul_nonneg (pow_nonneg hρ_pos.le _) (hB0 σ)) (Real.sqrt_nonneg _))
      (fun σ _ => ?_)
    have e1 : ∑ i, (ρ ^ kσ σ * uσ σ i) ^ 2 = (ρ ^ kσ σ) ^ 2 * ∑ i, uσ σ i ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
    rw [e1]
    calc (ρ ^ kσ σ) ^ 2 * ∑ i, uσ σ i ^ 2
        ≤ (ρ ^ kσ σ) ^ 2 * (Bσ σ ^ 2 * (CU * E)) :=
          mul_le_mul_of_nonneg_left (hU7 σ) (sq_nonneg _)
      _ = (ρ ^ kσ σ * Bσ σ * Real.sqrt (CU * E)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCUE]; ring
  have hsumB : ∑ σ, ρ ^ kσ σ * Bσ σ * Real.sqrt (CU * E) ≤ Real.sqrt ξ₂ * Real.sqrt E := by
    have h1 : ∑ σ, ρ ^ kσ σ * Bσ σ ≤ r * C0 := by
      calc ∑ σ, ρ ^ kσ σ * Bσ σ
          ≤ ∑ σ, r * ρ₀ ^ kσ σ * Bσ σ :=
            sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (hrpow σ) (hB0 σ)
        _ = r * ∑ σ, ρ₀ ^ kσ σ * Bσ σ := by
            rw [Finset.mul_sum]; refine sum_congr rfl fun σ _ => by ring
        _ ≤ r * C0 := mul_le_mul_of_nonneg_left hcnt hr_pos.le
    have hrC : r * (C0 * Real.sqrt CU) ≤ Real.sqrt ξ₂ := by
      have hr2 : r ≤ Real.sqrt ξ₂ / (C0 * Real.sqrt CU + 1) := min_le_right _ _
      calc r * (C0 * Real.sqrt CU)
          ≤ (Real.sqrt ξ₂ / (C0 * Real.sqrt CU + 1)) * (C0 * Real.sqrt CU) :=
            mul_le_mul_of_nonneg_right hr2 (mul_nonneg hC0 (Real.sqrt_nonneg _))
        _ ≤ (Real.sqrt ξ₂ / (C0 * Real.sqrt CU + 1)) * (C0 * Real.sqrt CU + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Real.sqrt_nonneg _) hden.le)
        _ = Real.sqrt ξ₂ := div_mul_cancel₀ _ hden.ne'
    rw [← Finset.sum_mul, Real.sqrt_mul hCU, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc (∑ σ, ρ ^ kσ σ * Bσ σ) * Real.sqrt CU
        ≤ (r * C0) * Real.sqrt CU := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = r * (C0 * Real.sqrt CU) := by ring
      _ ≤ Real.sqrt ξ₂ := hrC
  have hnn : 0 ≤ ∑ σ, ρ ^ kσ σ * Bσ σ * Real.sqrt (CU * E) :=
    sum_nonneg fun σ _ =>
      mul_nonneg (mul_nonneg (pow_nonneg hρ_pos.le _) (hB0 σ)) (Real.sqrt_nonneg _)
  calc ∑ i, qScal i ^ 2
      ≤ ∑ i, (∑ σ, ρ ^ kσ σ * uσ σ i) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (hq0 i) (hsum i) 2
    _ ≤ (∑ σ, ρ ^ kσ σ * Bσ σ * Real.sqrt (CU * E)) ^ 2 := hmink
    _ ≤ (Real.sqrt ξ₂ * Real.sqrt E) ^ 2 := pow_le_pow_left₀ hnn hsumB 2
    _ = ξ₂ * E := by rw [mul_pow, Real.sq_sqrt hξ₂.le, Real.sq_sqrt hE]

end CritFPTAS.SCB25

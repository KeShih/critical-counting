import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `b27_cyclic` (`proof/combination.md:40`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset

/-- Proof of node `b27_cyclic` (`proof/combination.md:40`). -/
theorem b27_cyclic_proof {ρ₀ C0 ξ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hC0 : 0 ≤ C0) (hξ₁ : 0 < ξ₁) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
      ∀ {Site Shp : Type*} [Fintype Site] [Fintype Shp]
        (kσ : Shp → ℕ) (hk : ∀ σ, 1 ≤ kσ σ)
        (qCyc : Site → ℝ) (hq0 : ∀ i, 0 ≤ qCyc i)
        (qσ : Shp → Site → ℝ) (hqσ : ∀ σ i, 0 ≤ qσ σ i)
        (Bσ : Shp → ℝ) (hB0 : ∀ σ, 0 ≤ Bσ σ) (Z E : ℝ),
        0 ≤ Z → Z ≤ E →
        (∀ i, qCyc i ≤ ∑ σ, ρ ^ kσ σ * qσ σ i) →
        (∀ σ, ∑ i, qσ σ i ^ 2 ≤ Bσ σ ^ 2 * Z) →
        (∑ σ, ρ₀ ^ kσ σ * Bσ σ ≤ C0) →
        ∑ i, qCyc i ^ 2 ≤ ξ₁ * E := by
  have hden : 0 < C0 + 1 := by linarith
  set r := min 1 (Real.sqrt ξ₁ / (C0 + 1)) with hrdef
  have hr_pos : 0 < r := lt_min one_pos (div_pos (Real.sqrt_pos.mpr hξ₁) hden)
  have hr_le1 : r ≤ 1 := min_le_left _ _
  set ρ := r * ρ₀ with hρdef
  have hρ_pos : 0 < ρ := mul_pos hr_pos hρ₀
  have hρ_le : ρ ≤ ρ₀ := by nlinarith
  refine ⟨ρ, hρ_pos, hρ_le, ?_⟩
  intro Site Shp _ _ kσ hk qCyc hq0 qσ hqσ Bσ hB0 Z E hZ hZE hsum hG5 hcnt
  have hrpow : ∀ σ, ρ ^ kσ σ ≤ r * ρ₀ ^ kσ σ := fun σ => by
    have hk1 : 1 ≤ kσ σ := hk σ
    have hpow : r ^ kσ σ ≤ r := by
      have : r ^ kσ σ ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_le1 hk1
      simpa using this
    rw [hρdef, mul_pow]
    exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hρ₀.le _)
  have hmink : ∑ i, (∑ σ, ρ ^ kσ σ * qσ σ i) ^ 2 ≤
      (∑ σ, ρ ^ kσ σ * Bσ σ * Real.sqrt Z) ^ 2 := by
    refine SCGen.minkowski_sum Finset.univ (fun σ i => ρ ^ kσ σ * qσ σ i)
      (fun σ => ρ ^ kσ σ * Bσ σ * Real.sqrt Z)
      (fun σ _ => mul_nonneg (mul_nonneg (pow_nonneg hρ_pos.le _) (hB0 σ)) (Real.sqrt_nonneg _))
      (fun σ _ => ?_)
    have e1 : ∑ i, (ρ ^ kσ σ * qσ σ i) ^ 2 = (ρ ^ kσ σ) ^ 2 * ∑ i, qσ σ i ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
    rw [e1]
    calc (ρ ^ kσ σ) ^ 2 * ∑ i, qσ σ i ^ 2
        ≤ (ρ ^ kσ σ) ^ 2 * (Bσ σ ^ 2 * Z) :=
          mul_le_mul_of_nonneg_left (hG5 σ) (sq_nonneg _)
      _ = (ρ ^ kσ σ * Bσ σ * Real.sqrt Z) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hZ]; ring
  have hsumB : ∑ σ, ρ ^ kσ σ * Bσ σ * Real.sqrt Z ≤ Real.sqrt ξ₁ * Real.sqrt Z := by
    have h1 : ∑ σ, ρ ^ kσ σ * Bσ σ ≤ r * C0 := by
      calc ∑ σ, ρ ^ kσ σ * Bσ σ
          ≤ ∑ σ, r * ρ₀ ^ kσ σ * Bσ σ :=
            sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (hrpow σ) (hB0 σ)
        _ = r * ∑ σ, ρ₀ ^ kσ σ * Bσ σ := by
            rw [Finset.mul_sum]; refine sum_congr rfl fun σ _ => by ring
        _ ≤ r * C0 := mul_le_mul_of_nonneg_left hcnt hr_pos.le
    have hrC : r * C0 ≤ Real.sqrt ξ₁ := by
      have hr2 : r ≤ Real.sqrt ξ₁ / (C0 + 1) := min_le_right _ _
      calc r * C0 ≤ (Real.sqrt ξ₁ / (C0 + 1)) * C0 := mul_le_mul_of_nonneg_right hr2 hC0
        _ ≤ (Real.sqrt ξ₁ / (C0 + 1)) * (C0 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Real.sqrt_nonneg _) hden.le)
        _ = Real.sqrt ξ₁ := div_mul_cancel₀ _ hden.ne'
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h1.trans hrC) (Real.sqrt_nonneg _)
  have hnn : 0 ≤ ∑ σ, ρ ^ kσ σ * Bσ σ * Real.sqrt Z :=
    sum_nonneg fun σ _ => mul_nonneg (mul_nonneg (pow_nonneg hρ_pos.le _) (hB0 σ)) (Real.sqrt_nonneg _)
  calc ∑ i, qCyc i ^ 2
      ≤ ∑ i, (∑ σ, ρ ^ kσ σ * qσ σ i) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (hq0 i) (hsum i) 2
    _ ≤ (∑ σ, ρ ^ kσ σ * Bσ σ * Real.sqrt Z) ^ 2 := hmink
    _ ≤ (Real.sqrt ξ₁ * Real.sqrt Z) ^ 2 := pow_le_pow_left₀ hnn hsumB 2
    _ = ξ₁ * Z := by rw [mul_pow, Real.sq_sqrt hξ₁.le, Real.sq_sqrt hZ]
    _ ≤ ξ₁ * E := mul_le_mul_of_nonneg_left hZE hξ₁.le

end CritFPTAS.SCB25

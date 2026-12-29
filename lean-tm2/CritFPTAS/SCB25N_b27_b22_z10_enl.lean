import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `b27_b22_z10_enl` (`proof/combination.md:48`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset CritFPTAS.SCCube

/-- Proof of node `b27_b22_z10_enl` (`proof/combination.md:48`). -/
theorem b27_b22_z10_enl_proof {η ρ₀ C0 ξ₃ : ℝ} (hη : 0 < η) (hρ₀ : 0 < ρ₀) (hC0 : 0 ≤ C0)
    (hξ₃ : 0 < ξ₃) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
      ∀ {ι : Type*} [Fintype ι] (supp P : ι → Finset ℤ) (rad : ι → ℤ → ℝ) (v : ι → ℝ)
        (hv : ∀ C, 0 ≤ v C)
        (hcover : ∀ C, ∀ i ∈ supp C, ∃ j ∈ P C, |((i - j : ℤ) : ℝ)| ≤ rad C j)
        (p : ℤ → ℝ) (E : ℝ), 0 ≤ E →
        (∀ j, ∑ C, (if j ∈ P C then v C * Real.exp (η * rad C j) else 0) ≤ ρ * p j) →
        (∑ j ∈ Finset.univ.biUnion P, p j ^ 2 ≤ C0 * E) →
        ∀ T : Finset ℤ, ∑ i ∈ T, (∑ C, if i ∈ supp C then v C else 0) ^ 2 ≤ ξ₃ * E := by
  have hb24_nn : 0 ≤ b24C η := sq_nonneg _
  have hden : 0 < b24C η * C0 + 1 := by positivity
  set ρ := min ρ₀ (Real.sqrt (ξ₃ / (b24C η * C0 + 1))) with hρdef
  have hρ_pos : 0 < ρ := lt_min hρ₀ (Real.sqrt_pos.mpr (div_pos hξ₃ hden))
  have hρ_le : ρ ≤ ρ₀ := min_le_left _ _
  have hρ_sq : ρ ^ 2 ≤ ξ₃ / (b24C η * C0 + 1) := by
    have h1 : ρ ≤ Real.sqrt (ξ₃ / (b24C η * C0 + 1)) := min_le_right _ _
    have h2 := pow_le_pow_left₀ hρ_pos.le h1 2
    rwa [Real.sq_sqrt (div_nonneg hξ₃.le hden.le)] at h2
  refine ⟨ρ, hρ_pos, hρ_le, ?_⟩
  intro ι _ supp P rad v hv hcover p E hE hp hsum T
  have hb := (b24 supp P rad v η hη hv hcover (fun j => ρ * p j) hp).2 T
  have hmul : b24C η * ∑ j ∈ Finset.univ.biUnion P, (ρ * p j) ^ 2 =
      b24C η * ρ ^ 2 * ∑ j ∈ Finset.univ.biUnion P, p j ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]; ring
  rw [hmul] at hb
  have hcoeff : b24C η * ρ ^ 2 * C0 ≤ ξ₃ := by
    have h1 : b24C η * C0 * ρ ^ 2 ≤ b24C η * C0 * (ξ₃ / (b24C η * C0 + 1)) :=
      mul_le_mul_of_nonneg_left hρ_sq (mul_nonneg hb24_nn hC0)
    have h2 : b24C η * C0 * (ξ₃ / (b24C η * C0 + 1)) ≤ ξ₃ := by
      rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith
    linarith
  calc ∑ i ∈ T, (∑ C, if i ∈ supp C then v C else 0) ^ 2
      ≤ b24C η * ρ ^ 2 * ∑ j ∈ Finset.univ.biUnion P, p j ^ 2 := hb
    _ ≤ b24C η * ρ ^ 2 * (C0 * E) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hb24_nn (sq_nonneg ρ))
    _ = (b24C η * ρ ^ 2 * C0) * E := by ring
    _ ≤ ξ₃ * E := mul_le_mul_of_nonneg_right hcoeff hE

end CritFPTAS.SCB25

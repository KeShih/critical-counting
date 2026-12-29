import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `n18_weighted` (`levels.md:263`). -/
theorem n18_weighted_proof : N18WeightedStmt := by
  intro Sp _ ν N C18 A R hν hC18 hA hN
  have swap : ∑ σ, ν σ * ∑ r ∈ range R, Real.exp (-((C18 + 1) * (r : ℝ))) * N r σ =
      ∑ r ∈ range R, Real.exp (-((C18 + 1) * (r : ℝ))) * ∑ σ, ν σ * N r σ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [swap]
  have key : ∀ r : ℕ, Real.exp (-((C18 + 1) * (r : ℝ))) * Real.exp (C18 * r) =
      (Real.exp (-1)) ^ r := by
    intro r
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  have hterm : ∀ r ∈ range R, Real.exp (-((C18 + 1) * (r : ℝ))) * ∑ σ, ν σ * N r σ ≤
      C18 * A * (Real.exp (-1)) ^ r := by
    intro r _
    calc Real.exp (-((C18 + 1) * (r : ℝ))) * ∑ σ, ν σ * N r σ
        ≤ Real.exp (-((C18 + 1) * (r : ℝ))) * (C18 * Real.exp (C18 * r) * A) :=
          mul_le_mul_of_nonneg_left (hN r) (Real.exp_pos _).le
      _ = C18 * A * (Real.exp (-((C18 + 1) * (r : ℝ))) * Real.exp (C18 * r)) := by ring
      _ = C18 * A * (Real.exp (-1)) ^ r := by rw [key]
  have he : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hq0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hq1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
    linarith
  have hgeom : ∑ r ∈ range R, (Real.exp (-1)) ^ r ≤ 2 :=
    (Finset.sum_le_sum fun r _ => pow_le_pow_left₀ hq0 hq1 r).trans (sum_geometric_two_le R)
  calc ∑ r ∈ range R, Real.exp (-((C18 + 1) * (r : ℝ))) * ∑ σ, ν σ * N r σ
      ≤ ∑ r ∈ range R, C18 * A * (Real.exp (-1)) ^ r := Finset.sum_le_sum hterm
    _ = C18 * A * ∑ r ∈ range R, (Real.exp (-1)) ^ r := by rw [Finset.mul_sum]
    _ ≤ C18 * A * 2 := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC18 hA)
    _ = 2 * C18 * A := by ring

end CritFPTAS.RD14L.N

import CritFPTAS.SCB26V2Defs

/-!
# SC-B26 v2 node proof: `r3_finsum`

Proves `SCB26.N.r3_finsum` (`SCB26V2Nodes.lean:20`; `combination.md:23`): Jensen for `exp` on the
uniform average over `s`, then the per-score moments.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real
open CritFPTAS.SCB26

/-- Node proof for `r3_finsum` (`combination.md:23`). -/
theorem r3_finsum_proof : R3FinSumStmt := by
  intro Ω κ _ q s f c C c₀ C₀ W hq hs hW hc hC hf hR3
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hw1 : ∑ _k ∈ s, (1 : ℝ) / s.card = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  have hpt : ∀ p, Real.exp (c₀ / s.card * ∑ k ∈ s, f k p) ≤
      (∑ k ∈ s, Real.exp (c k * f k p)) / s.card := by
    intro p
    have hJ := convexOn_exp.map_sum_le (t := s) (w := fun _ => (1 : ℝ) / s.card)
      (p := fun k => c₀ * f k p) (fun _ _ => by positivity) hw1 (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    calc Real.exp (c₀ / s.card * ∑ k ∈ s, f k p)
        = Real.exp (∑ k ∈ s, 1 / (s.card : ℝ) * (c₀ * f k p)) := by
          congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k ∈ s, 1 / (s.card : ℝ) * Real.exp (c₀ * f k p) := hJ
      _ ≤ ∑ k ∈ s, 1 / (s.card : ℝ) * Real.exp (c k * f k p) := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hc k hk) (hf k hk p))
      _ = (∑ k ∈ s, Real.exp (c k * f k p)) / s.card := by
          rw [← Finset.mul_sum]; ring
  calc ∑ p, q p * Real.exp (c₀ / s.card * ∑ k ∈ s, f k p)
      ≤ ∑ p, q p * ((∑ k ∈ s, Real.exp (c k * f k p)) / s.card) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hpt p) (hq p)
    _ = (∑ k ∈ s, ∑ p, q p * Real.exp (c k * f k p)) / s.card := by
        have hp : ∀ p, q p * ((∑ k ∈ s, Real.exp (c k * f k p)) / s.card) =
            ∑ k ∈ s, q p * Real.exp (c k * f k p) / s.card := fun p => by
          rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        simp_rw [hp, Finset.sum_div]
        exact Finset.sum_comm
    _ ≤ (∑ _k ∈ s, Real.exp (C₀ * W)) / s.card := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k hk => ?_) hN.le
        exact (hR3 k hk).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC k hk) hW))
    _ = Real.exp (C₀ * W) := by
        rw [Finset.sum_const, nsmul_eq_mul]; field_simp

end CritFPTAS.SCB26.N

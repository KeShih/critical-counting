import CritFPTAS.SCPlaceDefs

/-!
# Node proof `b21_with_required` (`SCPlaceN_b21_with_required`)

Proves `SCPlace.N.b21_with_required` verbatim (`placement.md:31, 45`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset Real
open CritFPTAS.SCCube (PlacementSys b20C poly_growth)

/-- `(B21)` with an additional required polynomial factor bounded on the unit polydisk (`placement.md:31, 45`). -/
theorem b21_with_required_proof : B21WithRequiredStmt := by
  classical
  intro Site Item _ _ _ _ S a w η α hη hα H hH D R WR hw hdiff hdeg hWR X Del hDel
  have hw0 : ∀ C, 0 ≤ w C := fun C => le_trans (norm_nonneg _) (hw C 0 (by simp))
  have hWR0 : 0 ≤ WR := le_trans (norm_nonneg _) (hWR 0 (by simp))
  set R0 := (∑ C, MvPolynomial.eval 0 (a C)).re + (b20C η + 1) * S.Qsum η w Finset.univ +
    η * X.card + α ^ 2 * ∑ i, H i ^ 2 with hR0
  have hdisk : ∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖MvPolynomial.eval z (R * S.partSumPoly a (Finset.univ \ Del))‖ ≤ WR * Real.exp R0 := by
    intro z hz
    rw [map_mul, norm_mul]
    have hZ : ‖MvPolynomial.eval z (S.partSumPoly a (Finset.univ \ Del))‖ ≤ Real.exp R0 := by
      have hev : MvPolynomial.eval z (S.partSumPoly a (Finset.univ \ Del)) =
          S.partSum (fun C => MvPolynomial.eval z (a C)) (Finset.univ \ Del) := by
        simp only [PlacementSys.partSumPoly, PlacementSys.partSum, map_sum, map_prod]
      rw [hev]
      refine (S.b20 (fun C => MvPolynomial.eval z (a C)) w (fun C => hw C z hz) η hη X Del
        hDel).trans (Real.exp_le_exp.2 ?_)
      have hlin := S.b21_linear a w η α hη.le hα H hH z hw0
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => hdiff C z hz))
      rw [hR0]; linarith
    exact mul_le_mul (hWR z hz) hZ (norm_nonneg _) hWR0
  have hdegAll : ∀ i, MvPolynomial.degreeOf i (R * S.partSumPoly a (Finset.univ \ Del)) ≤ D := by
    intro i
    unfold PlacementSys.partSumPoly
    rw [Finset.mul_sum]
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun A hA => ?_)
    exact hdeg A (Finset.mem_filter.1 hA).2 i
  have hg := poly_growth (R * S.partSumPoly a (Finset.univ \ Del)) D hdegAll
    (WR * Real.exp R0) hdisk (bPt α H)
  refine hg.trans ?_
  have hb : ∀ i, max 1 ‖bPt α H i‖ = max 1 (α * H i) := by
    intro i
    unfold bPt
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    exact max_eq_right (le_max_left _ _)
  simp_rw [hb]
  have hprod : ∏ i, (max 1 (α * H i)) ^ D ≤
      Real.exp ((D : ℝ) * (α ^ 2 * ∑ i, H i ^ 2)) := by
    calc ∏ i, (max 1 (α * H i)) ^ D
        ≤ ∏ i, Real.exp ((D : ℝ) * (α * H i) ^ 2) :=
          Finset.prod_le_prod₀ (fun i _ => pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
            fun i _ => PlacementSys.max_pow_le_exp _ (mul_nonneg hα.le (hH i)) D
      _ = Real.exp ((D : ℝ) * (α ^ 2 * ∑ i, H i ^ 2)) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  calc WR * Real.exp R0 * ∏ i, (max 1 (α * H i)) ^ D
      ≤ WR * Real.exp R0 * Real.exp ((D : ℝ) * (α ^ 2 * ∑ i, H i ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg hWR0 (Real.exp_pos _).le)
    _ = WR * Real.exp ((∑ C, MvPolynomial.eval 0 (a C)).re + (b20C η + 1) * S.Qsum η w Finset.univ +
        η * X.card + (1 + D) * α ^ 2 * ∑ i, H i ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, hR0]
        congr 2; ring

end CritFPTAS.SCPlace.N

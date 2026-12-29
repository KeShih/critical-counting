import CritFPTAS.SCPlaceDefs

/-!
# Node proof `b21_atomic_fix6` (`SCPlaceN_b21_atomic_fix6`)

Proves `SCPlace.N.b21_atomic_fix6` verbatim (`placement.md:45`; `A6A4-VERDICT` §5.1).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset Real

/-- Atomic FIX-6′ marked error monomial recovery, zero at `0`, polydisk/difference bounds, and degree (`placement.md:45`; `A6A4-VERDICT` §5.1). -/
theorem b21_atomic_fix6_proof {Site : Type*} [DecidableEq Site]
    (S_C E : Finset Site) (hES : E ⊆ S_C) (hEne : E.Nonempty)
    (α P : ℝ) (hα : 0 < α) (hP : 0 ≤ P) (H : Site → ℝ) (hH : ∀ i, 0 ≤ H i)
    (c : ℂ) (hc : ‖c‖ ≤ P * ∏ i ∈ E, H i) :
    MvPolynomial.eval (bPt α H) (atomicErrPoly α H c E) = c ∧
    MvPolynomial.eval 0 (atomicErrPoly α H c E) = 0 ∧
    (∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖MvPolynomial.eval z (atomicErrPoly α H c E)‖ ≤ atomicErrEnv α P E ∧
      ‖MvPolynomial.eval z (atomicErrPoly α H c E) - MvPolynomial.eval 0 (atomicErrPoly α H c E)‖ ≤
        atomicErrEnv α P E * ∑ i ∈ S_C, min 1 (α * H i)) ∧
    (∀ i : Site, MvPolynomial.degreeOf i (atomicErrPoly α H c E) ≤ if i ∈ E then 1 else 0) := by
  have hevB : MvPolynomial.eval (bPt α H) (atomicErrPoly α H c E) = c := by
    unfold atomicErrPoly
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    have hp : ∏ i ∈ E, (bPt α H i)⁻¹ * bPt α H i = 1 :=
      Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (bPt_ne_zero α H i)
    rw [hp, mul_one]
  have hev0 : MvPolynomial.eval 0 (atomicErrPoly α H c E) = 0 := by
    obtain ⟨i₀, hi₀⟩ := hEne
    unfold atomicErrPoly
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, Pi.zero_apply, mul_zero]
    rw [Finset.prod_eq_zero hi₀ rfl, mul_zero]
  refine ⟨hevB, hev0, ?_, ?_⟩
  · intro z hz
    have hnorm : ‖MvPolynomial.eval z (atomicErrPoly α H c E)‖ ≤
        atomicErrEnv α P E * ∏ i ∈ E, min 1 (α * H i) := by
      unfold atomicErrPoly atomicErrEnv
      simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, norm_mul, norm_prod]
      have hprod1 : ∏ i ∈ E, ‖(bPt α H i)⁻¹‖ * ‖z i‖ ≤ ∏ i ∈ E, (max 1 (α * H i))⁻¹ := by
        refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun i _ => ?_
        have hbn : ‖(bPt α H i)⁻¹‖ = (max 1 (α * H i))⁻¹ := by
          unfold bPt
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
        rw [hbn]
        calc (max 1 (α * H i))⁻¹ * ‖z i‖ ≤ (max 1 (α * H i))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (hz i) (inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)))
          _ = (max 1 (α * H i))⁻¹ := mul_one _
      calc ‖c‖ * ∏ i ∈ E, (‖(bPt α H i)⁻¹‖ * ‖z i‖)
          ≤ (P * ∏ i ∈ E, H i) * ∏ i ∈ E, (max 1 (α * H i))⁻¹ :=
            mul_le_mul hc hprod1 (Finset.prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg hP (Finset.prod_nonneg fun i _ => hH i))
        _ = P * ∏ i ∈ E, (H i / max 1 (α * H i)) := by
            rw [mul_assoc, ← Finset.prod_mul_distrib]
            simp_rw [← div_eq_mul_inv]
        _ = P * ∏ i ∈ E, (α⁻¹ * min 1 (α * H i)) := by
            congr 1
            exact Finset.prod_congr rfl fun i _ => div_max_one_eq_inv_mul_min hα (hH i)
        _ = P * (α⁻¹) ^ E.card * ∏ i ∈ E, min 1 (α * H i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    have hm0 : ∀ i, 0 ≤ min 1 (α * H i) := fun i => le_min zero_le_one (mul_nonneg hα.le (hH i))
    have hm1 : ∀ i, min 1 (α * H i) ≤ 1 := fun i => min_le_left _ _
    have henv0 : 0 ≤ atomicErrEnv α P E := by unfold atomicErrEnv; positivity
    have hprod_le_one : ∏ i ∈ E, min 1 (α * H i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => hm0 i) (fun i _ => hm1 i)
    obtain ⟨i₀, hi₀⟩ := hEne
    have hprod_le_single : ∏ i ∈ E, min 1 (α * H i) ≤ min 1 (α * H i₀) := by
      rw [← Finset.mul_prod_erase E _ hi₀]
      calc min 1 (α * H i₀) * ∏ i ∈ E.erase i₀, min 1 (α * H i)
          ≤ min 1 (α * H i₀) * 1 :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_one₀ (fun i _ => hm0 i) (fun i _ => hm1 i)) (hm0 i₀)
        _ = min 1 (α * H i₀) := mul_one _
    have hsingle_le_sum : min 1 (α * H i₀) ≤ ∑ i ∈ S_C, min 1 (α * H i) :=
      Finset.single_le_sum (fun i _ => hm0 i) (hES hi₀)
    refine ⟨hnorm.trans (by nlinarith), ?_⟩
    rw [hev0, sub_zero]
    exact hnorm.trans (mul_le_mul_of_nonneg_left (hprod_le_single.trans hsingle_le_sum) henv0)
  · intro i
    unfold atomicErrPoly
    calc MvPolynomial.degreeOf i (MvPolynomial.C c * ∏ j ∈ E, (MvPolynomial.C ((bPt α H j)⁻¹) * MvPolynomial.X j))
        ≤ MvPolynomial.degreeOf i (∏ j ∈ E, (MvPolynomial.C ((bPt α H j)⁻¹) * MvPolynomial.X j)) :=
          MvPolynomial.degreeOf_C_mul_le _ i c
      _ ≤ ∑ j ∈ E, MvPolynomial.degreeOf i (MvPolynomial.C ((bPt α H j)⁻¹) * MvPolynomial.X j) :=
          MvPolynomial.degreeOf_prod_le i E _
      _ ≤ ∑ j ∈ E, (if j = i then 1 else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (MvPolynomial.degreeOf_C_mul_le _ i _).trans ?_
          by_cases hji : j = i
          · subst hji; rw [if_pos rfl, MvPolynomial.degreeOf_X]; simp
          · rw [if_neg hji, MvPolynomial.degreeOf_X_of_ne (Ne.symm hji)]
      _ = if i ∈ E then 1 else 0 := by simp

end CritFPTAS.SCPlace.N

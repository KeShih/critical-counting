import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `obs_decor_sum` (`proof/combination.md:110`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset

/-- Proof of node `obs_decor_sum` (`proof/combination.md:110`). -/
theorem obs_decor_sum_proof {d m t : ℕ} (hd : 2 ≤ d) (Qd : AH.Quadrature d m) (w : Word d t)
    {Dec : Type*} [Fintype Dec] (Zdec : Dec → (Fin t → Fin m) → ℂ)
    (Ztot : (Fin t → Fin m) → ℂ) (hsum : ∀ ρ, Ztot ρ = ∑ D : Dec, Zdec D ρ)
    (wtD : Dec → ℝ) (hwt0 : ∀ D, 0 ≤ wtD D)
    {linRe χ χ' ε Cdec E Z : ℝ} (hCdec : 0 ≤ Cdec) (hε : 0 ≤ ε) (hZE : Z ≤ E)
    (hD : ∀ D, ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖Zdec D ρ‖ ^ 2 ≤
      2 * wtD D ^ 2 * Real.exp (2 * linRe + 2 * (χ + χ') * E))
    (hW9 : ∑ D : Dec, wtD D ≤ Cdec * Real.exp (ε * Z)) :
    ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖Ztot ρ‖ ^ 2 ≤
      (Real.sqrt 2 * Cdec) ^ 2 * Real.exp (2 * linRe + 2 * (χ + χ' + ε) * E) := by
  have hp0 : ∀ ρ : Fin t → Fin m, 0 ≤ AH.postW Qd w ρ := fun ρ => AH.postW_nonneg Qd w ρ
  have h1 : ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖Ztot ρ‖ ^ 2 ≤
      ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * (∑ D : Dec, ‖Zdec D ρ‖) ^ 2 := by
    refine sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ (hp0 ρ)
    rw [hsum ρ]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have hmink := AH.sqrt_wsum_sum_le (Finset.univ : Finset (Fin t → Fin m))
    (fun ρ => AH.postW Qd w ρ) (Finset.univ : Finset Dec) (fun D ρ => ‖Zdec D ρ‖)
    (fun ρ _ => hp0 ρ)
  have hsqrtD : ∀ D : Dec,
      Real.sqrt (∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖Zdec D ρ‖ ^ 2) ≤
        Real.sqrt 2 * wtD D * Real.exp (linRe + (χ + χ') * E) := fun D => by
    have heq : 2 * wtD D ^ 2 * Real.exp (2 * linRe + 2 * (χ + χ') * E) =
        (Real.sqrt 2 * wtD D * Real.exp (linRe + (χ + χ') * E)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hnn : 0 ≤ Real.sqrt 2 * wtD D * Real.exp (linRe + (χ + χ') * E) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hwt0 D)) (Real.exp_pos _).le
    have hDD := hD D
    rw [heq] at hDD
    calc Real.sqrt (∑ ρ, AH.postW Qd w ρ * ‖Zdec D ρ‖ ^ 2)
        ≤ Real.sqrt ((Real.sqrt 2 * wtD D * Real.exp (linRe + (χ + χ') * E)) ^ 2) :=
          Real.sqrt_le_sqrt hDD
      _ = Real.sqrt 2 * wtD D * Real.exp (linRe + (χ + χ') * E) := Real.sqrt_sq hnn
  have htot_sqrt : Real.sqrt (∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖Ztot ρ‖ ^ 2) ≤
      Real.sqrt 2 * Cdec * Real.exp (linRe + (χ + χ' + ε) * E) := by
    calc Real.sqrt (∑ ρ, AH.postW Qd w ρ * ‖Ztot ρ‖ ^ 2)
        ≤ Real.sqrt (∑ ρ, AH.postW Qd w ρ * (∑ D : Dec, ‖Zdec D ρ‖) ^ 2) := Real.sqrt_le_sqrt h1
      _ ≤ ∑ D : Dec, Real.sqrt (∑ ρ, AH.postW Qd w ρ * ‖Zdec D ρ‖ ^ 2) := hmink
      _ ≤ ∑ D : Dec, Real.sqrt 2 * wtD D * Real.exp (linRe + (χ + χ') * E) :=
          sum_le_sum fun D _ => hsqrtD D
      _ = Real.sqrt 2 * (∑ D : Dec, wtD D) * Real.exp (linRe + (χ + χ') * E) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ Real.sqrt 2 * (Cdec * Real.exp (ε * Z)) * Real.exp (linRe + (χ + χ') * E) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hW9 (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      _ ≤ Real.sqrt 2 * (Cdec * Real.exp (ε * E)) * Real.exp (linRe + (χ + χ') * E) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZE hε)) hCdec)
              (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      _ = Real.sqrt 2 * Cdec * Real.exp (linRe + (χ + χ' + ε) * E) := by
          have he : Real.exp (ε * E) * Real.exp (linRe + (χ + χ') * E) =
              Real.exp (linRe + (χ + χ' + ε) * E) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination Real.sqrt 2 * Cdec * he
  have hlhs_nn : 0 ≤ ∑ ρ : Fin t → Fin m, AH.postW Qd w ρ * ‖Ztot ρ‖ ^ 2 :=
    sum_nonneg fun ρ _ => mul_nonneg (hp0 ρ) (sq_nonneg _)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot_sqrt 2
  rw [Real.sq_sqrt hlhs_nn, mul_pow, ← Real.exp_nat_mul] at hsq
  refine hsq.trans_eq ?_
  congr 2; push_cast; ring

end CritFPTAS.SCB25

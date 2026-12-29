import CritFPTAS.CoefficientRules
import CritFPTAS.ShortShared4AH
import CritFPTAS.PublicTableLemmas
import CritFPTAS.AHAssembly

/-!
# Node `coefReadT0` (READOUT-ASM v4.1, `ShortShared4Nodes.lean`): proof

`coefReadT0_proof : NCoefReadT0Stmt` — `CoefReadOnPos → CoefReadOn`: at the empty path the coefficient
function is a scalar of modulus `≤ 1` (`Cpoly` is `c_*⁻¹` at `t = 0`, `AHPivotData.lean:207`; the exterior factor is
`M_T c_* U` with `U = 1`), read exactly by the constant table reading (`isTableReading_one`); "The empty path
uses the scalar one" (`pivots.md:111`).  The constants are those of `CoefReadOnPos`, unchanged.  Sorry-free.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ShortShared4.N

open Finset MeasureTheory CritFPTAS.AH

/-- At `t = 0` the coefficient functions have modulus at most one. -/
theorem abs_coefFn_t0_le {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
    (Qd : Quadrature d m) (R : ℕ) (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) (α : ℕ × ℕ × ℕ)
    (w : Word d 0) : |coefFn P Qd R Dp rb bexp n T α 0 w| ≤ 1 := by
  unfold coefFn condAvg
  rw [Fintype.sum_unique]
  have hU : P.dampU Dp rb bexp 0 w = 1 := rfl
  have hC : Cpoly P Qd R 0 w default = MvPolynomial.C (cstar d)⁻¹ := by
    simp [Cpoly]
  have hpost : postW Qd w (default : Fin 0 → Fin m) = 1 := by simp [postW]
  rw [hU, hpost]
  simp only [mul_one, one_mul]
  rw [hC, CritFPTAS.CoefficientRules.coeff_C]
  have hM : |maskV P n T 0 w| ≤ 1 := by
    unfold maskV maskT
    split_ifs <;> simp
  have hcc : |cstar d * (if (0 : Fin 3 →₀ ℕ) = monoIdx α then (cstar d)⁻¹ else 0)| ≤ 1 := by
    split_ifs
    · by_cases h0 : cstar d = 0
      · simp [h0]
      · rw [mul_inv_cancel₀ h0]; simp
    · simp
  calc |maskV P n T 0 w * cstar d * (if (0 : Fin 3 →₀ ℕ) = monoIdx α then (cstar d)⁻¹ else 0)|
      = |maskV P n T 0 w| * |cstar d * (if (0 : Fin 3 →₀ ℕ) = monoIdx α then (cstar d)⁻¹ else 0)| := by
        rw [mul_assoc, abs_mul]
    _ ≤ 1 * 1 := mul_le_mul hM hcc (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **Node `coefReadT0`**: `CoefReadOnPos … Adm → CoefReadOn … Adm`. -/
theorem coefReadT0_proof : NCoefReadT0Stmt := by
  intro d hd m Qd R Adm h
  obtain ⟨rb₀, h⟩ := h
  refine ⟨rb₀, fun rb hrb => ?_⟩
  obtain ⟨bexp₀, h⟩ := h rb hrb
  refine ⟨bexp₀, fun bexp hbexp CT Cd D₀ => ?_⟩
  obtain ⟨κ, c, B, aA2, CH, CQ, r₁, C₁, hκ, hc, ha, hκa, hBa, hC₁, h⟩ := h bexp hbexp CT Cd D₀
  refine ⟨κ, c, B, aA2, CH, CQ, r₁, C₁, hκ, hc, ha, hκa, hBa, hC₁, ?_⟩
  intro V _ _ P Dp n t s hs0 hs1 hn hAdm hD T hT0 hT1 α hα
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    set c₀ : ℝ := coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α 0 default with hc₀
    refine ⟨fun _ _ => c₀ * 1, ?_, ?_⟩
    · refine ((isTableReading_one P _).inGaugeT_smul c₀).mono ?_
      have hL : 0 ≤ scaleL n s := (AH.one_le_scaleL hs0 hs1).trans' zero_le_one
      calc |c₀| ≤ 1 := abs_coefFn_t0_le P Qd R _ rb bexp n T α default
        _ ≤ gaugeExp C₁ n s := by
          unfold gaugeExp
          exact Real.one_le_exp (mul_nonneg hC₁ hL)
    · rw [levelNormSq_eq, Fintype.sum_unique]
      have h0 : c₀ * 1 - coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α 0 default = 0 := by
        rw [hc₀]; ring
      simp only [h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  · exact h V P Dp n t s hs0 hs1 hn hAdm hD ht T hT0 hT1 α hα

end CritFPTAS.ShortShared4.N

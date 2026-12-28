import CritFPTAS.SCShortDefs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Proof of `s4_fourier_tail` (`SCShortN_s4_fourier_tail`, sorry-free)

Source: `proof/shortening.md:140–142`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open MeasureTheory
open scoped ContDiff

private lemma rho_eq_zero_outside {ρ : ℝ → ℝ} (hρ : ThDensOK ρ) {t : ℝ}
    (ht : t < 1 / 2 ∨ 1 < t) : ρ t = 0 := by
  by_contra hne
  have hmem := hρ.2.2.1 t hne
  rcases ht with hlt | hgt <;> linarith

private lemma thCDF_eq_intervalIntegral {ρ : ℝ → ℝ} (hρ : ThDensOK ρ) (x : ℝ) :
    thCDF ρ x = ∫ t in (0 : ℝ)..x, ρ t := by
  unfold thCDF
  rcases le_or_gt 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ioc]
    congr 1
    ext t
    by_cases h1 : t ∈ Set.Ioc 0 x
    · have h2 : t ∈ Set.Iic x := h1.2
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : t ∈ Set.Iic x
      · rw [Set.indicator_of_mem h2]
        have ht0 : t ≤ 0 := le_of_not_gt fun hgt => h1 ⟨hgt, h2⟩
        exact rho_eq_zero_outside hρ (Or.inl (by linarith))
      · rw [Set.indicator_of_notMem h2]
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.le,
      ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
    have hL : (Set.Iic x).indicator ρ = 0 := by
      ext t
      by_cases h : t ∈ Set.Iic x
      · rw [Set.indicator_of_mem h]
        exact rho_eq_zero_outside hρ (Or.inl (by linarith [Set.mem_Iic.mp h]))
      · simp [Set.indicator_of_notMem h]
    have hR : (Set.Ioc x 0).indicator ρ = 0 := by
      ext t
      by_cases h : t ∈ Set.Ioc x 0
      · rw [Set.indicator_of_mem h]
        exact rho_eq_zero_outside hρ (Or.inl (by linarith [h.2]))
      · simp [Set.indicator_of_notMem h]
    simp [hL, hR]

private lemma thTail_contDiff {ρ : ℝ → ℝ} (hρ : ThDensOK ρ) :
    ContDiff ℝ ∞ (thTail ρ) := by
  have hρ_infty : ContDiff ℝ ∞ ρ := contDiff_infty.2 hρ.1
  have hρ_cont : Continuous ρ := hρ_infty.continuous
  have hfun : thCDF ρ = fun x => ∫ t in (0 : ℝ)..x, ρ t :=
    funext (thCDF_eq_intervalIntegral hρ)
  have hderiv : ∀ x : ℝ, HasDerivAt (thCDF ρ) (ρ x) x := fun x => by
    rw [hfun]
    exact intervalIntegral.integral_hasDerivAt_right (hρ_cont.intervalIntegrable 0 x)
      hρ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hρ_cont.continuousAt
  have hcdf_infty : ContDiff ℝ ∞ (thCDF ρ) := by
    refine contDiff_infty_iff_deriv.2 ⟨fun x => (hderiv x).differentiableAt, ?_⟩
    have hd : deriv (thCDF ρ) = ρ := funext fun x => (hderiv x).deriv
    rwa [hd]
  exact contDiff_const.sub hcdf_infty

private lemma thTail_eq_zero_of_one_le {ρ : ℝ → ℝ} (hρ : ThDensOK ρ) {x : ℝ} (hx : 1 ≤ x) :
    thTail ρ x = 0 := by
  unfold thTail thCDF
  have heq : ∫ t in Set.Iic x, ρ t = ∫ t in Set.Icc (1 / 2 : ℝ) 1, ρ t := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Icc]
    congr 1
    ext t
    by_cases h1 : t ∈ Set.Icc (1 / 2 : ℝ) 1
    · have h2 : t ∈ Set.Iic x := le_trans h1.2 hx
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : t ∈ Set.Iic x
      · rw [Set.indicator_of_mem h2]
        have hout : t < 1 / 2 ∨ 1 < t := by
          rcases lt_or_ge t (1 / 2) with hlt | hge
          · exact Or.inl hlt
          · exact Or.inr (lt_of_not_ge fun hle => h1 ⟨hge, hle⟩)
        exact rho_eq_zero_outside hρ hout
      · rw [Set.indicator_of_notMem h2]
  rw [heq, hρ.2.2.2, sub_self]

/-- Proof of node `s4_fourier_tail` (`proof/shortening.md:140`). -/
theorem s4_fourier_tail_proof : S4FourierTailStmt := by
  intro ρ hρ
  let χ : ℝ → ℝ := fun x => Real.smoothTransition (x + 1)
  let gR : ℝ → ℝ := fun x => χ x * thTail ρ x
  let g : ℝ → ℂ := fun x => (gR x : ℂ)
  have hχ_smooth : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hgR_smooth : ContDiff ℝ ∞ gR := hχ_smooth.mul (thTail_contDiff hρ)
  have hg_smooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hgR_smooth
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro t ht
    have hgR_ne : gR t ≠ 0 := by
      intro h0
      exact ht (by simp [g, h0])
    constructor
    · exact le_of_not_gt fun hlt => hgR_ne (by
        have hχ0 : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [gR, hχ0])
    · exact le_of_not_gt fun hgt => hgR_ne (by
        have ht0 : thTail ρ t = 0 := thTail_eq_zero_of_one_le hρ hgt.le
        simp [gR, ht0])
  let gS : SchwartzMap ℝ ℂ := hg_supp.toSchwartzMap hg_smooth
  let gHat : ℝ → ℂ := FourierTransform.fourier (gS : ℝ → ℂ)
  have hgHat_int : Integrable gHat := by
    change Integrable (FourierTransform.fourier (gS : ℝ → ℂ))
    rw [← SchwartzMap.fourier_coe]
    exact (FourierTransform.fourier gS).integrable
  have hinv : FourierTransformInv.fourierInv gHat = (gS : ℝ → ℂ) :=
    gS.continuous.fourierInv_fourier_eq gS.integrable hgHat_int
  refine ⟨max 1 (∫ ξ : ℝ, ‖gHat ξ‖), gHat, le_max_left _ _, hgHat_int, le_max_right _ _, ?_⟩
  intro x hx
  have hχ1 : χ x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hgx : gS x = (thTail ρ x : ℂ) := by
    change (gR x : ℂ) = (thTail ρ x : ℂ)
    simp [gR, hχ1]
  have hpt := congr_fun hinv x
  rw [Real.fourierInv_eq', hgx] at hpt
  rw [← hpt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hin : inner ℝ ξ x = x * ξ := by simp
  simp only [smul_eq_mul, hin]
  rw [mul_comm]
  congr 1
  congr 1
  push_cast
  ring

end CritFPTAS.SCShort

import CritFPTAS.SCShortDefs

/-!
# Proof of `s4_fourier_prod` (`SCShortN_s4_fourier_prod`, sorry-free)

Source: `proof/shortening.md:140–142`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset MeasureTheory

/-- Proof of node `s4_fourier_prod` (`proof/shortening.md:140`). -/
theorem s4_fourier_prod_proof : S4FourierTailStmt → S4FourierStmt := by
  intro hTail ρ hρ
  obtain ⟨CF, gHat, hCF, hint, hnorm, hrep⟩ := hTail ρ hρ
  refine ⟨CF, gHat, hCF, hint, hnorm, hrep, ?_⟩
  intro ι _ Spass Sfail Ostar coef hdisj hnn
  have hterm : ∀ j ∈ Spass ∪ Sfail,
      (thTail ρ (∑ o ∈ Ostar, coef j o) : ℂ) =
        ∫ ξ : ℝ, gHat ξ *
          ∏ o ∈ Ostar, Complex.exp (2 * Real.pi * Complex.I * ξ * coef j o) := by
    intro j hj
    have hsum_nn : 0 ≤ ∑ o ∈ Ostar, coef j o := Finset.sum_nonneg (hnn j hj)
    rw [hrep _ hsum_nn]
    congr 1
    funext ξ
    congr 1
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  have hcdf_eq : ∀ j ∈ Sfail,
      (thCDF ρ (∑ o ∈ Ostar, coef j o) : ℂ) = 1 + (-(thTail ρ (∑ o ∈ Ostar, coef j o) : ℂ)) := by
    intro j _
    unfold thTail
    push_cast
    ring
  have hfail : ∏ j ∈ Sfail, (thCDF ρ (∑ o ∈ Ostar, coef j o) : ℂ) =
      ∑ T ∈ Sfail.powerset, (-1 : ℂ) ^ T.card *
        ∏ j ∈ T, (thTail ρ (∑ o ∈ Ostar, coef j o) : ℂ) := by
    calc ∏ j ∈ Sfail, (thCDF ρ (∑ o ∈ Ostar, coef j o) : ℂ)
        = ∏ j ∈ Sfail, (1 + (-(thTail ρ (∑ o ∈ Ostar, coef j o) : ℂ))) :=
          Finset.prod_congr rfl hcdf_eq
      _ = ∑ T ∈ Sfail.powerset, ∏ j ∈ T, (-(thTail ρ (∑ o ∈ Ostar, coef j o) : ℂ)) := by
          rw [Finset.prod_one_add]
      _ = ∑ T ∈ Sfail.powerset, (-1 : ℂ) ^ T.card *
            ∏ j ∈ T, (thTail ρ (∑ o ∈ Ostar, coef j o) : ℂ) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.prod_neg]
  rw [hfail, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTsub : T ⊆ Sfail := Finset.mem_powerset.mp hT
  have hdisjT : Disjoint Spass T := hdisj.mono_right hTsub
  have hmul : (∏ j ∈ Spass, (thTail ρ (∑ o ∈ Ostar, coef j o) : ℂ)) *
      ((-1 : ℂ) ^ T.card * ∏ j ∈ T, (thTail ρ (∑ o ∈ Ostar, coef j o) : ℂ)) =
      (-1 : ℂ) ^ T.card * ∏ j ∈ Spass ∪ T, (thTail ρ (∑ o ∈ Ostar, coef j o) : ℂ) := by
    rw [Finset.prod_union hdisjT]; ring
  rw [hmul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  apply hterm j
  rcases Finset.mem_union.mp hj with h1 | h2
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ (hTsub h2)

end CritFPTAS.SCShort

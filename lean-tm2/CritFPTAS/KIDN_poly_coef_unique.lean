import CritFPTAS.CoefficientRules
import CritFPTAS.KIDDefs
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Node proof `poly_coef_unique` (`KIDN_poly_coef_unique`)

Proves `KIDNodes.poly_coef_unique` verbatim (`AHRDv2Model.lean:169`, `AHV8.lean:117`).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset
open CritFPTAS.SC.Phi

private lemma monoIdx_inj {α₁ α₂ : ℕ × ℕ × ℕ} (h : AH.monoIdx α₁ = AH.monoIdx α₂) : α₁ = α₂ := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  simp [AH.monoIdx] at h0 h1 h2
  rcases α₁ with ⟨a1, b1, c1⟩
  rcases α₂ with ⟨a2, b2, c2⟩
  simp only at h0 h1 h2
  simp [h0, h1, h2]

private lemma eval_monoIdx_prod (u : Fin 3 → ℂ) (α : ℕ × ℕ × ℕ) :
    (∏ i : Fin 3, u i ^ (AH.monoIdx α) i) =
      u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 := by
  rw [Fin.prod_univ_three]
  simp [AH.monoIdx]

/-- Polynomial coefficient uniqueness on `Fin 3 → ℂ`, `Cpoly` expansion, and `postW` sum to `coefFn` (`AHRDv2Model.lean:169`, `AHV8.lean:117`). -/
theorem poly_coef_unique_proof {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (R : ℕ) (Dp : V → ℝ)
    (rb bexp n degU : ℕ) (T : ℝ) (w : Word d t) :
    (∀ (f g : ℕ × ℕ × ℕ → ℂ),
      (∀ α, α ∉ AH.boxU degU → f α = 0 ∧ g α = 0) →
      (∀ u : Fin 3 → ℂ,
        ∑ α ∈ AH.boxU degU, u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * f α =
          ∑ α ∈ AH.boxU degU, u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * g α) →
      ∀ α, f α = g α) ∧
    (∀ (ρ : Fin t → Fin m), CpolyDegBound P Qd R degU w ρ →
      (∀ u : Fin 3 → ℂ,
        AH.evalC3 (u 0) (u 1) (u 2) (AH.Cpoly P Qd R t w ρ) =
          ∑ α ∈ AH.boxU degU, u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 *
            ((AddMonoidAlgebra.coeff (AH.Cpoly P Qd R t w ρ) (AH.monoIdx α) : ℝ) : ℂ)) ∧
      (∀ α, α ∉ AH.boxU degU →
        AddMonoidAlgebra.coeff (AH.Cpoly P Qd R t w ρ) (AH.monoIdx α) = 0)) ∧
    (∀ (f : (Fin t → Fin m) → ℕ × ℕ × ℕ → ℂ) (α : ℕ × ℕ × ℕ),
      (∀ ρ, f ρ α = ((extFull P Dp rb bexp n T t w : ℝ) : ℂ) *
        ((AddMonoidAlgebra.coeff (AH.Cpoly P Qd R t w ρ) (AH.monoIdx α) : ℝ) : ℂ)) →
      ∑ ρ, (AH.postW Qd w ρ : ℂ) * f ρ α =
        ((AH.coefFn P Qd R Dp rb bexp n T α t w : ℝ) : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g h0 heq α
    by_cases hα : α ∈ AH.boxU degU
    · set Pf : MvPolynomial (Fin 3) ℂ :=
        ∑ β ∈ AH.boxU degU, MvPolynomial.monomial (AH.monoIdx β) (f β)
      set Pg : MvPolynomial (Fin 3) ℂ :=
        ∑ β ∈ AH.boxU degU, MvPolynomial.monomial (AH.monoIdx β) (g β)
      have heval : ∀ (h : ℕ × ℕ × ℕ → ℂ) (u : Fin 3 → ℂ),
          MvPolynomial.eval u (∑ β ∈ AH.boxU degU, MvPolynomial.monomial (AH.monoIdx β) (h β)) =
            ∑ β ∈ AH.boxU degU, u 0 ^ β.1 * u 1 ^ β.2.1 * u 2 ^ β.2.2 * h β := by
        intro h u
        rw [map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          eval_monoIdx_prod, mul_comm]
      have hfun : ∀ u : Fin 3 → ℂ, MvPolynomial.eval u Pf = MvPolynomial.eval u Pg := fun u => by
        rw [heval f u, heval g u, heq u]
      have hPeq : Pf = Pg := MvPolynomial.funext hfun
      have hcoef := congrArg ((AddMonoidAlgebra.coeff · (AH.monoIdx α))) hPeq
      simp only [Pf, Pg, MvPolynomial.coeff_sum, CritFPTAS.CoefficientRules.coeff_monomial] at hcoef
      have hite : ∀ (h : ℕ × ℕ × ℕ → ℂ),
          (∑ β ∈ AH.boxU degU, if AH.monoIdx β = AH.monoIdx α then h β else 0) = h α := by
        intro h
        have hc : ∀ β ∈ AH.boxU degU,
            (if AH.monoIdx β = AH.monoIdx α then h β else 0) = if β = α then h β else 0 := by
          intro β _
          by_cases hβα : β = α
          · subst hβα; simp
          · rw [if_neg hβα, if_neg (fun hm => hβα (monoIdx_inj hm))]
        rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' _ _ _, if_pos hα]
      rw [hite f, hite g] at hcoef
      exact hcoef
    · rw [(h0 α hα).1, (h0 α hα).2]
  · intro ρ hdeg
    set Q := AH.Cpoly P Qd R t w ρ
    have hsub : Q.support ⊆ (AH.boxU degU).image AH.monoIdx := by
      intro μ hμ
      obtain ⟨h0, h1, h2⟩ := hdeg μ hμ
      refine Finset.mem_image.mpr ⟨(μ 0, μ 1, μ 2), ?_, ?_⟩
      · unfold AH.boxU
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨by omega, by omega, by omega⟩
      · ext i
        fin_cases i <;> simp [AH.monoIdx]
    refine ⟨?_, ?_⟩
    · intro u
      unfold AH.evalC3
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      rw [Finset.sum_subset hsub (fun μ _ hμ => by
        simp [MvPolynomial.notMem_support_iff.mp hμ])]
      rw [Finset.sum_image (fun _ _ _ _ h => monoIdx_inj h)]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hv : (![u 0, u 1, u 2] : Fin 3 → ℂ) = u := by
        ext i; fin_cases i <;> rfl
      rw [hv, eval_monoIdx_prod]
      simp [mul_comm]
    · intro α hα
      by_contra hne
      have hmem : AH.monoIdx α ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
      obtain ⟨β, hβ, heq⟩ := Finset.mem_image.mp (hsub hmem)
      rw [monoIdx_inj heq] at hβ
      exact hα hβ
  · intro f α hf
    simp_rw [hf]
    unfold AH.coefFn AH.condAvg extFull
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring

end CritFPTAS.SC.KID

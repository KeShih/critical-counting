import Mathlib.Algebra.MvPolynomial.Basic

/-! The coefficient rules below compare the monomial written in the polynomial
with the index requested by the caller, in that order. The orientation matters
when a proof rewrites the condition with a fact about a particular exponent. -/
namespace CritFPTAS.CoefficientRules

variable {σ R : Type*} [CommSemiring R]

theorem coeff_zero (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl

variable [DecidableEq σ]

theorem coeff_monomial (m n : σ →₀ ℕ) (a : R) :
    (MvPolynomial.monomial n a).coeff m = if n = m then a else 0 := by
  rw [MvPolynomial.coeff_monomial]
  exact ite_cond_congr (propext eq_comm)

theorem coeff_C (m : σ →₀ ℕ) (a : R) :
    (MvPolynomial.C a : MvPolynomial σ R).coeff m = if 0 = m then a else 0 := by
  rw [MvPolynomial.coeff_C]
  exact ite_cond_congr (propext eq_comm)

theorem coeff_one (m : σ →₀ ℕ) :
    (1 : MvPolynomial σ R).coeff m = if 0 = m then 1 else 0 := by
  rw [MvPolynomial.coeff_one]
  exact ite_cond_congr (propext eq_comm)

theorem coeff_X (i : σ) (m : σ →₀ ℕ) :
    (MvPolynomial.X i : MvPolynomial σ R).coeff m =
      if Finsupp.single i 1 = m then 1 else 0 := by
  rw [MvPolynomial.coeff_X]
  exact ite_cond_congr (propext eq_comm)

end CritFPTAS.CoefficientRules

import CriticalCounting.Fourier.SelectorCNF
import CriticalCounting.Fourier.SelectorMoment
import CriticalCounting.Fourier.SelectorTail

/-!
# Exponential ANOVA tail for conjunctions of unary and binary tests

The two selector draws have the product law and are independent.  Inputs of
zero mass are permitted.  The estimate controls squared L² energy, not its
square root, and has no hidden dependence on the number of coordinates.
-/

open Finset CriticalCounting.Fourier

namespace CriticalCounting.Integration.Selector

variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}

/-- The exact finite selector identity discharges the transfer hypothesis;
the compiled width-two formula discharges the Boolean moment hypothesis. -/
theorem anova_tail_of_selectorCNF
    (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (tests : List (SelectorCNF.Test Ω)) (k : ℕ) :
    (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => k ≤ A.card),
      ∑ x : ∀ i, Ω i, (∏ i, μ i (x i)) * (anova μ A (SelectorCNF.value tests) x) ^ 2) ≤
      4 * Real.exp (-Real.log (257 / 256) * (k : ℝ)) := by
  classical
  let ν (x : ∀ i, Ω i) := ∏ i, μ i (x i)
  have hν0 (x : ∀ i, Ω i) : 0 ≤ ν x := Finset.prod_nonneg fun i _ => hμ0 i (x i)
  have hν1 : ∑ x, ν x = 1 := by
    unfold ν
    rw [← Fintype.prod_sum (κ := Ω) μ]
    exact Finset.prod_eq_one fun i _ => hμ1 i
  let M (x y : ∀ i, Ω i) :=
    spectralMoment (fun z : Cube m => SelectorCNF.value tests
      (fun i => if z i then y i else x i)) (129 / 128)
  have hM (x y : ∀ i, Ω i) : M x y ≤ 4 := by
    unfold M
    rw [SelectorCNF.pullback]
    exact Switch.twoCNF_indicator_moment _ (SelectorCNF.width tests x y)
  let w (A : Finset (Fin m)) := ∑ x : ∀ i, Ω i, ν x * (anova μ A (SelectorCNF.value tests) x) ^ 2
  have hw (A : Finset (Fin m)) : 0 ≤ w A :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hν0 x) (sq_nonneg _)
  exact selector_moment_tail (n := m) ν hν0 hν1 M hM w hw
    (selector_moment hμ1 (SelectorCNF.value tests) (129 / 128)) k

/-- The exact truncation bound, with the first omitted degree k+1. -/
theorem anova_trunc_error_of_selectorCNF
    (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (tests : List (SelectorCNF.Test Ω)) (k : ℕ) :
    (∑ x : ∀ i, Ω i, (∏ i, μ i (x i)) *
      (SelectorCNF.value tests x - anovaTrunc μ k (SelectorCNF.value tests) x) ^ 2) ≤
        4 * Real.exp (-Real.log (257 / 256) * (k.succ : ℝ)) := by
  rw [anova_trunc_error_eq hμ1]
  exact anova_tail_of_selectorCNF hμ0 hμ1 tests k.succ

end CriticalCounting.Integration.Selector

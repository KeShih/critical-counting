import CriticalCounting.Walks.Prop31.Anova.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Exponential chords for sums of independent bounded variables (blueprint lemma A9)

Paper (§4, "One scale"): *"For each `x` the independent quantities `T_j = G(x, A_j)` lie in
`[0, P_0]` ... Exponential chords give
`e^{-L^2-C} ≤ E e^{-∑_j T_j/P_0} ≤ exp(-(1-e^{-1}) ∑_j E T_j/P_0)`. ... The positive exponential
chord gives `E e^{∑_j T_j/P_0} ≤ exp((e-1) ∑_j E T_j/P_0)`."*

Blueprint `B1-sec4.md`, A9: if `y_a : Ω_a → [0,1]` (on the support of `ν_a`) and
`Y = ∑_a y_a(u_a)`, then `E e^{-Y} ≤ exp(-(1-e^{-1}) ∑_a E y_a)` and
`E e^{Y} ≤ exp((e-1) ∑_a E y_a)`.  Here `∑_a E y_a = ∑_a ∑_x ν_a(x) y_a(x) = E Y`
(`E_sum_coord`).

Proof: chords of the convex exponential on `[0,1]`, `1 + z ≤ e^z`, and independence
(`E_prod_coord`).
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v

lemma exp_neg_le_chord {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Real.exp (-y) ≤ 1 - (1 - Real.exp (-1)) * y := by
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-1)) (sub_nonneg.2 h1) h0
    (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
  have e : Real.exp (-y) = Real.exp (y * -1) := by ring_nf
  rw [e]
  linarith

lemma exp_le_chord {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Real.exp y ≤ 1 + (Real.exp 1 - 1) * y := by
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.2 h1) h0
    (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
  linarith

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]

namespace PW

variable (P : PW Ω)

/-- Expectation of a function of one coordinate. -/
lemma E_coord (a : ι) (g : Ω a → ℝ) : P.E (fun ω => g (ω a)) = ∑ x, P.p a x * g x := by
  rw [← P.E_intOut a]
  have : P.intOut a (fun ω => g (ω a)) = fun _ => ∑ x, P.p a x * g x := by
    funext ω; simp [intOut, smul_eq_mul]
  rw [this, E_const]

lemma E_sum_coord (y : ∀ a, Ω a → ℝ) :
    P.E (fun ω => ∑ a, y a (ω a)) = ∑ a, ∑ x, P.p a x * y a x := by
  rw [P.E_sum]
  exact sum_congr rfl fun a _ => P.E_coord a (y a)

/-- A9, negative chord. -/
theorem E_exp_neg_sum_le (y : ∀ a, Ω a → ℝ)
    (hy : ∀ a x, P.p a x ≠ 0 → 0 ≤ y a x ∧ y a x ≤ 1) :
    P.E (fun ω => Real.exp (-∑ a, y a (ω a))) ≤
      Real.exp (-(1 - Real.exp (-1)) * ∑ a, ∑ x, P.p a x * y a x) := by
  have hprod : (fun ω : ∀ i, Ω i => Real.exp (-∑ a, y a (ω a))) =
      fun ω => ∏ a, Real.exp (-y a (ω a)) := by
    funext ω; rw [← Real.exp_sum, sum_neg_distrib]
  rw [hprod, P.E_prod_coord (fun a x => Real.exp (-y a x)), mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun a _ => sum_nonneg fun x _ =>
    mul_nonneg (P.nonneg a x) (Real.exp_pos _).le) fun a _ => ?_
  set c := 1 - Real.exp (-1)
  have h1 : ∑ x, P.p a x * Real.exp (-y a x) ≤ ∑ x, P.p a x * (1 - c * y a x) := by
    refine sum_le_sum fun x _ => ?_
    by_cases hp : P.p a x = 0
    · simp [hp]
    · exact mul_le_mul_of_nonneg_left (exp_neg_le_chord (hy a x hp).1 (hy a x hp).2)
        (P.nonneg a x)
  have h2 : ∑ x, P.p a x * (1 - c * y a x) = 1 - c * ∑ x, P.p a x * y a x := by
    rw [show (1 : ℝ) - c * ∑ x, P.p a x * y a x = ∑ x, P.p a x - c * ∑ x, P.p a x * y a x by
      rw [P.sum_one], mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have h3 := Real.add_one_le_exp (-c * ∑ x, P.p a x * y a x)
  linarith

/-- A9, positive chord. -/
theorem E_exp_sum_le (y : ∀ a, Ω a → ℝ)
    (hy : ∀ a x, P.p a x ≠ 0 → 0 ≤ y a x ∧ y a x ≤ 1) :
    P.E (fun ω => Real.exp (∑ a, y a (ω a))) ≤
      Real.exp ((Real.exp 1 - 1) * ∑ a, ∑ x, P.p a x * y a x) := by
  have hprod : (fun ω : ∀ i, Ω i => Real.exp (∑ a, y a (ω a))) =
      fun ω => ∏ a, Real.exp (y a (ω a)) := by
    funext ω; rw [Real.exp_sum]
  rw [hprod, P.E_prod_coord (fun a x => Real.exp (y a x)), mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun a _ => sum_nonneg fun x _ =>
    mul_nonneg (P.nonneg a x) (Real.exp_pos _).le) fun a _ => ?_
  set c := Real.exp 1 - 1
  have h1 : ∑ x, P.p a x * Real.exp (y a x) ≤ ∑ x, P.p a x * (1 + c * y a x) := by
    refine sum_le_sum fun x _ => ?_
    by_cases hp : P.p a x = 0
    · simp [hp]
    · exact mul_le_mul_of_nonneg_left (exp_le_chord (hy a x hp).1 (hy a x hp).2)
        (P.nonneg a x)
  have h2 : ∑ x, P.p a x * (1 + c * y a x) = 1 + c * ∑ x, P.p a x * y a x := by
    rw [show (1 : ℝ) + c * ∑ x, P.p a x * y a x = ∑ x, P.p a x + c * ∑ x, P.p a x * y a x by
      rw [P.sum_one], mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have h3 := Real.add_one_le_exp (c * ∑ x, P.p a x * y a x)
  linarith

end PW

end CriticalCounting.Walks.Prop31.Anova

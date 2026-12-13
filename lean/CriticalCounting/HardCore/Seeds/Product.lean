import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.DependsOn

/-!
# Product laws of independent seeds

Paper, Appendix E ("Independent midpoint coordinates"): "Given the path the seeds are
independent, each subject to one quantile restriction"; §2: "The norm uses the original seed law."

Coordinates `i : ι` take values in finite alphabets `Ω i` with probability vectors `μ i`; the
product law is `pmass μ x = ∏_i μ i (x i)` (the same formula as
`Integration.Selector.productMass`) and `pexp μ f = Σ_x pmass μ x f x`.

## Main results

* `sum_pmass`, `pexp_const`: the product law is a probability law.
* `pexp_coord`: a function of one coordinate has the one-coordinate expectation.
* `pexp_mul_of_dependsOn` (**independence**): if `f` reads only the coordinates in a set `S`
  and `g` only those outside `S`, then `E[f g] = E[f] E[g]`.
-/

open Finset Function

set_option linter.unusedSectionVars false

namespace CriticalCounting.Seeds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- The product law of independent coordinates. -/
def pmass (μ : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∏ i, μ i (x i)

/-- Expectation under the product law. -/
def pexp (μ : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) : ℝ := ∑ x, pmass μ x * f x

variable {μ : ∀ i, Ω i → ℝ}

lemma pmass_nonneg (hμ0 : ∀ i ω, 0 ≤ μ i ω) (x : ∀ i, Ω i) : 0 ≤ pmass μ x :=
  Finset.prod_nonneg fun i _ => hμ0 i (x i)

lemma pmass_pos (hμ : ∀ i ω, 0 < μ i ω) (x : ∀ i, Ω i) : 0 < pmass μ x :=
  Finset.prod_pos fun i _ => hμ i (x i)

lemma sum_pmass (hμ1 : ∀ i, ∑ ω, μ i ω = 1) : ∑ x, pmass μ x = 1 := by
  unfold pmass
  rw [← Fintype.prod_sum]
  simp [hμ1]

lemma pexp_const (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (c : ℝ) : pexp μ (fun _ => c) = c := by
  unfold pexp
  rw [← Finset.sum_mul, sum_pmass hμ1, one_mul]

/-- Linearity of the expectation over a finite sum. -/
lemma pexp_sum_mul {κ : Type*} [Fintype κ] (c : κ → ℝ) (g : κ → (∀ i, Ω i) → ℝ) :
    pexp μ (fun x => ∑ q, c q * g q x) = ∑ q, c q * pexp μ (g q) := by
  unfold pexp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ => by ring

/-- A function of one coordinate. -/
lemma pexp_coord (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (j : ι) (g : Ω j → ℝ) :
    pexp μ (fun x => g (x j)) = ∑ ω, μ j ω * g ω := by
  let g' : ∀ i, Ω i → ℝ := Function.update (fun i (_ : Ω i) => (1 : ℝ)) j g
  have h1 : ∀ x : ∀ i, Ω i, pmass μ x * g (x j) = ∏ i, μ i (x i) * g' i (x i) := by
    intro x
    rw [Finset.prod_mul_distrib, pmass]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp [g']
    · intro i _ hij; simp [g', Function.update_of_ne hij]
    · simp
  unfold pexp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i ω => μ i ω * g' i ω), Finset.prod_eq_single j]
  · simp [g']
  · intro i _ hij; simp [g', Function.update_of_ne hij, hμ1 i]
  · simp

/-- **Independence of functions of disjoint coordinate sets.** -/
theorem pexp_mul_of_dependsOn (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (p : ι → Prop) [DecidablePred p]
    {f g : (∀ i, Ω i) → ℝ} (hf : DependsOn f {i | p i}) (hg : DependsOn g {i | ¬ p i}) :
    pexp μ (fun x => f x * g x) = pexp μ f * pexp μ g := by
  have hne : ∀ i, Nonempty (Ω i) := by
    intro i
    by_contra h
    rw [not_nonempty_iff] at h
    have := hμ1 i
    simp at this
  let e := Equiv.piEquivPiSubtypeProd p Ω
  let a : (∀ i : {i // p i}, Ω i) → ℝ := fun y => ∏ i : {i // p i}, μ i (y i)
  let b : (∀ i : {i // ¬ p i}, Ω i) → ℝ := fun z => ∏ i : {i // ¬ p i}, μ i (z i)
  have hb1 : ∑ z, b z = 1 := by
    simp only [b]
    rw [← Fintype.prod_sum (fun (i : {i // ¬ p i}) (ω : Ω i) => μ i ω)]
    simp [hμ1]
  have hsplit : ∀ F : (∀ i, Ω i) → ℝ, pexp μ F = ∑ y, ∑ z, a y * b z * F (e.symm (y, z)) := by
    intro F
    unfold pexp
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    congr 1
    unfold pmass
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
  let y0 : ∀ i : {i // p i}, Ω i := fun i => Classical.choice (hne i)
  let z0 : ∀ i : {i // ¬ p i}, Ω i := fun i => Classical.choice (hne i)
  have hF : ∀ y z, f (e.symm (y, z)) = f (e.symm (y, z0)) := by
    intro y z
    apply hf
    intro i hi
    have hi' : p i := hi
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi']
  have hG : ∀ y z, g (e.symm (y, z)) = g (e.symm (y0, z)) := by
    intro y z
    apply hg
    intro i hi
    have hi' : ¬ p i := hi
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi']
  rw [hsplit, hsplit f, hsplit g]
  simp_rw [hF, hG]
  have e1 : ∑ y, ∑ z, a y * b z * f (e.symm (y, z0)) = ∑ y, a y * f (e.symm (y, z0)) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show (∑ z, a y * b z * f (e.symm (y, z0))) = (a y * f (e.symm (y, z0))) * ∑ z, b z by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring, hb1, mul_one]
  have e2 : ∑ y, ∑ z, a y * b z * g (e.symm (y0, z)) = ∑ z, b z * g (e.symm (y0, z)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [show (∑ y, a y * b z * g (e.symm (y0, z))) = (b z * g (e.symm (y0, z))) * ∑ y, a y by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring]
    have ha1 : ∑ y, a y = 1 := by
      simp only [a]
      rw [← Fintype.prod_sum (fun (i : {i // p i}) (ω : Ω i) => μ i ω)]
      simp [hμ1]
    rw [ha1, mul_one]
  rw [e1, e2, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  ring

end CriticalCounting.Seeds

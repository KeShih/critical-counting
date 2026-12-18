import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Basic

/-!
# Finite product probability spaces: integrating out coordinates

Lane L2 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §4, paragraphs
"Replacing intervals" and "Restoring legality").  This file is the measure-theoretic base:
pure finite probability, no walks / hard-core definitions.

Paper context (§4, "One scale"): *"The independent interiors are the coordinates. The required
squared mass is the average tail in the number of these coordinates"*.  The coordinates are
independent with finite ranges, so the product law is a finite product of probability vectors.

Setting.  An index type `ι` (finite, decidable equality; the paper uses `Fin m`), finite
coordinate types `Ω i`, and probability weights `P.p i : Ω i → ℝ` (nonnegative, summing to
one; zero weights are allowed).  Points of the product are `ω : ∀ i, Ω i` with weight
`P.wt ω = ∏ i, P.p i (ω i)`.  All functions take values in a real vector space `M`
(in practice `ℝ` or `ℂ`).

Definitions.
* `P.E f = ∑ ω, P.wt ω • f ω` (expectation).
* `P.intOut j f ω = ∑ a, P.p j a • f (update ω j a)` (integrate out coordinate `j`).
* `P.avg T f ω = ∑ η, P.wt η • f (T.piecewise η ω)` (integrate out the coordinates in `T`;
  the paper's conditional expectation given the coordinates outside `T`).
* `IndepOf j f` (does not depend on coordinate `j`), `DepOn S f` (depends only on `S`).

Main facts: `E_intOut`, `intOut_comm`, `avg_insert`, `E_avg`, `avg_avg`, `avg_univ`,
`avg_mul_left`, `E_mul_of_depOn` (independence of disjoint coordinate blocks),
`E_prod_coord` (expectation of a product of one-coordinate functions).

No deviations from the paper (this is standard background the paper uses implicitly).
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v w

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]

/-- Probability weights on the coordinates of a finite product space. -/
structure PW (Ω : ι → Type v) [∀ i, Fintype (Ω i)] where
  /-- the weight of a value of coordinate `i` -/
  p : ∀ i, Ω i → ℝ
  nonneg : ∀ i a, 0 ≤ p i a
  sum_one : ∀ i, ∑ a, p i a = 1

/-- `f` does not depend on coordinate `j`. -/
def IndepOf {M : Type w} (j : ι) (f : (∀ i, Ω i) → M) : Prop :=
  ∀ ω (a : Ω j), f (update ω j a) = f ω

/-- `f` depends only on the coordinates in `S`. -/
def DepOn {M : Type w} (S : Finset ι) (f : (∀ i, Ω i) → M) : Prop :=
  ∀ ω ω' : ∀ i, Ω i, (∀ j ∈ S, ω j = ω' j) → f ω = f ω'

lemma DepOn.indepOf {M : Type w} {S : Finset ι} {f : (∀ i, Ω i) → M} (h : DepOn S f) {j : ι}
    (hj : j ∉ S) : IndepOf j f := by
  intro ω a
  refine h _ _ fun i hi => ?_
  rw [update_of_ne (by rintro rfl; exact hj hi)]

lemma DepOn.mono {M : Type w} {S S' : Finset ι} {f : (∀ i, Ω i) → M} (h : DepOn S f)
    (hS : S ⊆ S') : DepOn S' f := fun ω ω' hω => h ω ω' fun j hj => hω j (hS hj)

lemma depOn_const {M : Type w} (S : Finset ι) (c : M) : DepOn (Ω := Ω) S (fun _ => c) :=
  fun _ _ _ => rfl

lemma DepOn.comp₂ {M N K : Type*} {S T : Finset ι} {f : (∀ i, Ω i) → M} {g : (∀ i, Ω i) → N}
    (hf : DepOn S f) (hg : DepOn T g) (F : M → N → K) :
    DepOn (S ∪ T) (fun ω => F (f ω) (g ω)) := by
  intro ω ω' h
  simp only
  rw [hf ω ω' fun j hj => h j (mem_union_left _ hj), hg ω ω' fun j hj => h j (mem_union_right _ hj)]

/-- Changing all coordinates in `T` does not change a function independent of each of them. -/
lemma piecewise_of_indep {M : Type w} {T : Finset ι} {f : (∀ i, Ω i) → M}
    (h : ∀ j ∈ T, IndepOf j f) (η ω : ∀ i, Ω i) : f (T.piecewise η ω) = f ω := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    rw [piecewise_insert, h j (mem_insert_self _ _)]
    exact ih fun i hi => h i (mem_insert_of_mem hi)

lemma depOn_compl_of_indep {M : Type w} {T : Finset ι} {f : (∀ i, Ω i) → M}
    (h : ∀ j ∈ T, IndepOf j f) : DepOn (univ \ T) f := by
  intro ω ω' hω
  have : ω' = T.piecewise ω' ω := by
    funext i
    by_cases hi : i ∈ T
    · simp [hi]
    · rw [piecewise_eq_of_notMem _ _ _ hi, hω i (by simp [hi])]
  rw [this, piecewise_of_indep h]

namespace PW

variable (P : PW Ω)

/-- Product weight of a point. -/
def wt (ω : ∀ i, Ω i) : ℝ := ∏ i, P.p i (ω i)

lemma wt_nonneg (ω : ∀ i, Ω i) : 0 ≤ P.wt ω := prod_nonneg fun i _ => P.nonneg i (ω i)

lemma sum_wt : ∑ ω : (∀ i, Ω i), P.wt ω = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (fun i a => P.p i a)]
  simp [P.sum_one]

lemma wt_update_mul (ω : ∀ i, Ω i) (j : ι) (a : Ω j) :
    P.wt (update ω j a) * P.p j (ω j) = P.wt ω * P.p j a := by
  unfold wt
  rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j (fun i => P.p i (ω i))]
  have : ∏ i ∈ ({j}ᶜ : Finset ι), P.p i (update ω j a i) = ∏ i ∈ {j}ᶜ, P.p i (ω i) := by
    refine prod_congr rfl fun i hi => ?_
    rw [update_of_ne (by simpa using hi)]
  rw [this, update_self]
  ring

/-- Swapping coordinate `j` with an auxiliary value is a bijection of `Ω × Ω j`. -/
lemma sum_update_swap {M : Type w} [AddCommMonoid M] (j : ι) (F : (∀ i, Ω i) → Ω j → M) :
    ∑ ω, ∑ a, F ω a = ∑ ω, ∑ a, F (update ω j a) (ω j) := by
  let e : ((∀ i, Ω i) × Ω j) → ((∀ i, Ω i) × Ω j) := fun x => (update x.1 j x.2, x.1 j)
  have he : Involutive e := by
    rintro ⟨ω, a⟩
    simp [e]
  have h := Equiv.sum_comp (he.toPerm e) (fun x => F x.1 x.2)
  simp only [Involutive.coe_toPerm, Fintype.sum_prod_type, e] at h
  exact h.symm

section Module

variable {M : Type w} [AddCommGroup M] [Module ℝ M]

/-- Expectation under the product law. -/
def E (f : (∀ i, Ω i) → M) : M := ∑ ω, P.wt ω • f ω

/-- Integrate out coordinate `j`. -/
def intOut (j : ι) (f : (∀ i, Ω i) → M) (ω : ∀ i, Ω i) : M := ∑ a, P.p j a • f (update ω j a)

/-- Integrate out all coordinates in `T` (conditional expectation given the coordinates
outside `T`). -/
def avg (T : Finset ι) (f : (∀ i, Ω i) → M) (ω : ∀ i, Ω i) : M :=
  ∑ η, P.wt η • f (T.piecewise η ω)

lemma E_const (c : M) : P.E (fun _ => c) = c := by
  simp [E, ← sum_smul, P.sum_wt]

lemma E_add (f g : (∀ i, Ω i) → M) : P.E (fun ω => f ω + g ω) = P.E f + P.E g := by
  simp [E, smul_add, sum_add_distrib]

lemma E_sub (f g : (∀ i, Ω i) → M) : P.E (fun ω => f ω - g ω) = P.E f - P.E g := by
  simp [E, smul_sub, sum_sub_distrib]

lemma E_sum {κ : Type*} (s : Finset κ) (f : κ → (∀ i, Ω i) → M) :
    P.E (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, P.E (f k) := by
  simp only [E, smul_sum]
  exact sum_comm

lemma E_zero : P.E (fun _ => (0 : M)) = 0 := by simp [E]

lemma E_intOut (j : ι) (f : (∀ i, Ω i) → M) : P.E (P.intOut j f) = P.E f := by
  unfold E intOut
  simp_rw [smul_sum, smul_smul]
  rw [sum_update_swap j (fun ω a => (P.wt ω * P.p j a) • f (update ω j a))]
  simp_rw [update_idem, update_eq_self, P.wt_update_mul, mul_comm (P.wt _), ← smul_smul,
    ← sum_smul, P.sum_one, one_smul]

lemma intOut_update (j : ι) (f : (∀ i, Ω i) → M) (ω : ∀ i, Ω i) (b : Ω j) :
    P.intOut j f (update ω j b) = P.intOut j f ω := by
  simp [intOut]

lemma indepOf_intOut (j : ι) (f : (∀ i, Ω i) → M) : IndepOf j (P.intOut j f) :=
  fun ω b => P.intOut_update j f ω b

lemma intOut_of_indep {j : ι} {f : (∀ i, Ω i) → M} (h : IndepOf j f) : P.intOut j f = f := by
  funext ω
  simp only [intOut]
  rw [sum_congr rfl fun a _ => by rw [h ω a], ← sum_smul, P.sum_one, one_smul]

lemma intOut_intOut_self (j : ι) (f : (∀ i, Ω i) → M) :
    P.intOut j (P.intOut j f) = P.intOut j f :=
  P.intOut_of_indep (P.indepOf_intOut j f)

lemma intOut_comm (i j : ι) (f : (∀ i, Ω i) → M) :
    P.intOut i (P.intOut j f) = P.intOut j (P.intOut i f) := by
  by_cases hij : i = j
  · subst hij; rfl
  funext ω
  simp only [intOut, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [update_comm hij, mul_comm]

lemma intOut_add (j : ι) (f g : (∀ i, Ω i) → M) :
    P.intOut j (fun ω => f ω + g ω) = fun ω => P.intOut j f ω + P.intOut j g ω := by
  funext ω; simp [intOut, smul_add, sum_add_distrib]

lemma intOut_sub (j : ι) (f g : (∀ i, Ω i) → M) :
    P.intOut j (fun ω => f ω - g ω) = fun ω => P.intOut j f ω - P.intOut j g ω := by
  funext ω; simp [intOut, smul_sub, sum_sub_distrib]

lemma intOut_sum {κ : Type*} (j : ι) (s : Finset κ) (f : κ → (∀ i, Ω i) → M) :
    P.intOut j (fun ω => ∑ k ∈ s, f k ω) = fun ω => ∑ k ∈ s, P.intOut j (f k) ω := by
  funext ω; simp only [intOut, smul_sum]; exact sum_comm

lemma intOut_zero (j : ι) : P.intOut j (fun _ : (∀ i, Ω i) => (0 : M)) = fun _ => 0 := by
  funext ω; simp [intOut]

lemma intOut_smul (j : ι) (c : ℝ) (f : (∀ i, Ω i) → M) :
    P.intOut j (fun ω => c • f ω) = fun ω => c • P.intOut j f ω := by
  funext ω; simp only [intOut, smul_sum, smul_comm c]

/-! ### Integrating out a set of coordinates -/

lemma avg_empty (f : (∀ i, Ω i) → M) : P.avg ∅ f = f := by
  funext ω
  simp [avg, ← sum_smul, P.sum_wt]

lemma avg_univ (f : (∀ i, Ω i) → M) : P.avg univ f = fun _ => P.E f := by
  funext ω
  simp [avg, E]

lemma avg_insert {j : ι} {T : Finset ι} (hj : j ∉ T) (f : (∀ i, Ω i) → M) :
    P.avg (insert j T) f = P.intOut j (P.avg T f) := by
  funext ω
  -- write the left side as an expectation of `η ↦ H η (η j)`
  set H : (∀ i, Ω i) → Ω j → M := fun η a => f (T.piecewise η (update ω j a)) with hH
  have hpw : ∀ η, (insert j T).piecewise η ω = T.piecewise η (update ω j (η j)) := by
    intro η
    funext i
    by_cases hi : i = j
    · subst hi; simp [hj]
    · by_cases hiT : i ∈ T <;> simp [hi, hiT]
  have hHind : ∀ η b a, H (update η j b) a = H η a := by
    intro η b a
    simp only [hH]
    congr 1
    funext i
    by_cases hiT : i ∈ T
    · have : i ≠ j := by rintro rfl; exact hj hiT
      simp [hiT, this]
    · simp [hiT]
  have h1 : P.avg (insert j T) f ω = P.E (fun η => H η (η j)) := by
    simp only [avg, E, hpw, hH]
  rw [h1, ← P.E_intOut j]
  simp only [E, intOut, avg, update_self, hHind, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun η _ => ?_
  rw [smul_comm]

lemma E_avg (T : Finset ι) (f : (∀ i, Ω i) → M) : P.E (P.avg T f) = P.E f := by
  induction T using Finset.induction_on with
  | empty => rw [avg_empty]
  | insert j T hj ih => rw [P.avg_insert hj, E_intOut, ih]

lemma avg_update {j : ι} {T : Finset ι} (hj : j ∈ T) (f : (∀ i, Ω i) → M) (ω : ∀ i, Ω i)
    (b : Ω j) : P.avg T f (update ω j b) = P.avg T f ω := by
  simp only [avg]
  refine sum_congr rfl fun η _ => ?_
  congr 2
  funext i
  by_cases hi : i ∈ T
  · simp [hi]
  · have : i ≠ j := by rintro rfl; exact hi hj
    simp [hi, this]

lemma indepOf_avg {j : ι} {T : Finset ι} (hj : j ∈ T) (f : (∀ i, Ω i) → M) :
    IndepOf j (P.avg T f) := fun ω b => P.avg_update hj f ω b

lemma depOn_avg (T : Finset ι) (f : (∀ i, Ω i) → M) : DepOn (univ \ T) (P.avg T f) :=
  depOn_compl_of_indep fun _ hj => P.indepOf_avg hj f

/-- `avg` preserves independence of a coordinate. -/
lemma IndepOf.avg {j : ι} {f : (∀ i, Ω i) → M} (h : IndepOf j f) (T : Finset ι) :
    IndepOf j (P.avg T f) := by
  intro ω b
  by_cases hj : j ∈ T
  · exact P.avg_update hj f ω b
  simp only [PW.avg]
  refine sum_congr rfl fun η _ => ?_
  rw [← update_piecewise_of_notMem (s := T) (f := η) (g := ω) hj b, h]

/-- `avg` preserves dependence on a set of coordinates. -/
lemma DepOn.avg {S : Finset ι} {f : (∀ i, Ω i) → M} (h : DepOn S f) (T : Finset ι) :
    DepOn S (P.avg T f) := by
  intro ω ω' hω
  simp only [PW.avg]
  refine sum_congr rfl fun η _ => ?_
  congr 1
  refine h _ _ fun j hj => ?_
  by_cases hjT : j ∈ T
  · simp [hjT]
  · simp [hjT, hω j hj]

lemma avg_of_indep {T : Finset ι} {f : (∀ i, Ω i) → M} (h : ∀ j ∈ T, IndepOf j f) :
    P.avg T f = f := by
  funext ω
  simp [avg, piecewise_of_indep h, ← sum_smul, P.sum_wt]

lemma intOut_avg (j : ι) (T : Finset ι) (f : (∀ i, Ω i) → M) :
    P.intOut j (P.avg T f) = P.avg T (P.intOut j f) := by
  induction T using Finset.induction_on with
  | empty => simp [avg_empty]
  | insert i T hi ih => rw [P.avg_insert hi, P.avg_insert hi, intOut_comm, ih]

lemma avg_insert' {j : ι} (T : Finset ι) (f : (∀ i, Ω i) → M) :
    P.avg (insert j T) f = P.intOut j (P.avg T f) := by
  by_cases hj : j ∈ T
  · rw [insert_eq_of_mem hj, P.intOut_of_indep (P.indepOf_avg hj f)]
  · exact P.avg_insert hj f

lemma avg_avg (S T : Finset ι) (f : (∀ i, Ω i) → M) :
    P.avg S (P.avg T f) = P.avg (S ∪ T) f := by
  induction S using Finset.induction_on with
  | empty => simp [avg_empty]
  | insert j S hj ih => rw [P.avg_insert hj, ih, insert_union, avg_insert']

lemma avg_eq_zero_of_intOut {j : ι} {T : Finset ι} (hj : j ∈ T) {f : (∀ i, Ω i) → M}
    (h : P.intOut j f = fun _ => 0) : P.avg T f = fun _ => 0 := by
  rw [← insert_erase hj, P.avg_insert (notMem_erase j T), intOut_avg, h]
  funext ω
  simp [avg]

lemma avg_add (T : Finset ι) (f g : (∀ i, Ω i) → M) :
    P.avg T (fun ω => f ω + g ω) = fun ω => P.avg T f ω + P.avg T g ω := by
  funext ω; simp [avg, smul_add, sum_add_distrib]

lemma avg_sub (T : Finset ι) (f g : (∀ i, Ω i) → M) :
    P.avg T (fun ω => f ω - g ω) = fun ω => P.avg T f ω - P.avg T g ω := by
  funext ω; simp [avg, smul_sub, sum_sub_distrib]

lemma avg_sum {κ : Type*} (T : Finset ι) (s : Finset κ) (f : κ → (∀ i, Ω i) → M) :
    P.avg T (fun ω => ∑ k ∈ s, f k ω) = fun ω => ∑ k ∈ s, P.avg T (f k) ω := by
  funext ω; simp only [avg, smul_sum]; exact sum_comm

lemma avg_zero (T : Finset ι) : P.avg T (fun _ : (∀ i, Ω i) => (0 : M)) = fun _ => 0 := by
  funext ω; simp [avg]

end Module

/-! ### Products -/

section Ring

variable {R : Type w} [CommRing R] [Algebra ℝ R]

lemma intOut_mul_left {j : ι} {g : (∀ i, Ω i) → R} (hg : IndepOf j g) (f : (∀ i, Ω i) → R) :
    P.intOut j (fun ω => g ω * f ω) = fun ω => g ω * P.intOut j f ω := by
  funext ω
  simp only [intOut, mul_sum]
  exact sum_congr rfl fun a _ => by rw [hg ω a, mul_smul_comm]

lemma avg_mul_left {T : Finset ι} {g : (∀ i, Ω i) → R} (hg : ∀ j ∈ T, IndepOf j g)
    (f : (∀ i, Ω i) → R) :
    P.avg T (fun ω => g ω * f ω) = fun ω => g ω * P.avg T f ω := by
  funext ω
  simp only [avg, piecewise_of_indep hg, mul_sum, mul_smul_comm]

lemma E_mul_const (f : (∀ i, Ω i) → R) (c : R) : P.E (fun ω => f ω * c) = P.E f * c := by
  simp only [E, sum_mul, smul_mul_assoc]

/-- `E (g * f) = 0` when `f` integrates to zero in a coordinate on which `g` does not depend. -/
lemma E_mul_eq_zero {j : ι} {g f : (∀ i, Ω i) → R} (hg : IndepOf j g)
    (hf : P.intOut j f = fun _ => 0) : P.E (fun ω => g ω * f ω) = 0 := by
  rw [← P.E_intOut j, P.intOut_mul_left hg, hf]
  simp [E]

/-- Independence of disjoint blocks of coordinates. -/
lemma E_mul_of_depOn {S : Finset ι} {g f : (∀ i, Ω i) → R} (hg : DepOn S g)
    (hf : ∀ j ∈ S, IndepOf j f) : P.E (fun ω => g ω * f ω) = P.E g * P.E f := by
  have hgi : ∀ j ∈ univ \ S, IndepOf j g := fun j hj => hg.indepOf (by simpa using hj)
  rw [← P.E_avg (univ \ S), P.avg_mul_left hgi]
  have : P.avg (univ \ S) f = fun _ => P.E f := by
    rw [← P.avg_of_indep hf, avg_avg, sdiff_union_of_subset (subset_univ S), avg_univ,
      P.avg_of_indep hf]
  rw [this, E_mul_const]

end Ring

/-- Expectation of a product of one-coordinate functions. -/
lemma E_prod_coord (g : ∀ i, Ω i → ℝ) :
    P.E (fun ω => ∏ i, g i (ω i)) = ∏ i, ∑ a, P.p i a * g i a := by
  simp only [E, wt, smul_eq_mul, ← prod_mul_distrib]
  rw [Fintype.prod_sum (fun i a => P.p i a * g i a)]

end PW

end CriticalCounting.Walks.Prop31.Anova

import CriticalCounting.Walks.Prop31.Top.Markov

/-!
# Walks/Prop31/Top/Comp: a component depends only on the endpoints and the active interiors

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4,
paragraph "The projections" (`paper/critical-counting-walks.tex`, l. 379):

> In the simultaneous orthogonal decomposition, call `I` active where `E_I` acts by zero. The
> active intervals are closed under taking ancestors. The product of the inactive projections
> removes all maximal inactive interiors. What remains is determined by the endpoints and the
> midpoints of the active intervals.

## Formalization

For a letter-driven chain `D` and a laminar family of intervals `[lo i, hi i]` (`Lam`), let
`F = D.fam lo hi …` be the commuting family of interval projections.  For `A ⊆ 𝓘`:

* `comp_eq_zero_of_nested`: if `i ∈ A`, `j ∈ 𝓘 \ A` and `[lo i, hi i] ⊆ [lo j, hi j]`, the
  component vanishes (upward closure of the active set).
* `dep_comp`: if `g` depends only on the states at `R₀ ⊇` all endpoints, then the component
  `F.act (F.comp 𝓘 A) g` depends only on the states at
  `Ret 𝓘 A R₀ = R₀ \ ⋃_{i ∈ 𝓘 \ A} (lo i, hi i)`, the positions outside every inactive interior.

The proof follows the paper: the inactive projections are applied first (in any order; an
interval inside an already removed interior acts trivially, otherwise its endpoints survive and
locality applies), then the factors `1 − E_I` of the active intervals, whose endpoints are not
inside any inactive interior by upward closure.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Top

open Finset
open scoped IsMulCommutative

namespace Driven

variable {α β ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq ι] {t : ℕ}
  (D : Driven α β t) {lo hi : ι → ℕ} (hle : ∀ i, lo i ≤ hi i)
  (hlam : ∀ i j, Lam (lo i) (hi i) (lo j) (hi j))

/-- The positions outside every inactive interior. -/
def Ret (lo hi : ι → ℕ) (𝓘 A : Finset ι) (R₀ : Set ℕ) : Set ℕ :=
  {j | j ∈ R₀ ∧ ∀ i ∈ 𝓘 \ A, ¬ (lo i < j ∧ j < hi i)}

/-- Upward closure of the nonzero components. -/
theorem comp_eq_zero_of_nested {𝓘 A : Finset ι} {i j : ι} (hiA : i ∈ A) (hjA : j ∈ 𝓘 \ A)
    (h1 : lo j ≤ lo i) (h2 : hi i ≤ hi j) : (D.fam lo hi hle hlam).comp 𝓘 A = 0 :=
  CommFam.comp_eq_zero_of_le (D.E_mul_E_inner h1 h2) hiA hjA

/-- Laminarity: an endpoint of `J` lies in the interior of `K` only if `J ⊆ K`. -/
lemma endpt_not_mem {a b a' b' : ℕ} (hab : a ≤ b) (hlam : Lam a b a' b')
    (hn : ¬ (a' ≤ a ∧ b ≤ b')) : ¬ (a' < a ∧ a < b') ∧ ¬ (a' < b ∧ b < b') := by
  unfold Lam at hlam; omega

/-- The union of the interiors of a set of intervals. -/
def Uni (lo hi : ι → ℕ) (M : Finset ι) : Set ℕ := {j | ∃ i ∈ M, lo i < j ∧ j < hi i}

/-- **Products of interval projections** (any order, any subset of a laminar family): if `g`
depends only on the states at `R₀ ∋` all endpoints, then `∏_{i ∈ M} E_i g` depends only on the states
at `R₀` outside the interiors of `M`.  An interval inside an already removed interior acts
trivially; otherwise its endpoints survive and locality applies. -/
theorem dep_prod_el (M : Finset ι) {R₀ : Set ℕ} (hR₀ : ∀ i ∈ M, lo i ∈ R₀ ∧ hi i ∈ R₀)
    {g : (Fin t → α) → ℂ} (hg : D.DepOn R₀ g) :
    D.DepOn (R₀ \ Uni lo hi M)
      ((D.fam lo hi hle hlam).act (∏ i ∈ M, (D.fam lo hi hle hlam).el i) g) := by
  set F := D.fam lo hi hle hlam with hF
  induction M using Finset.induction_on with
  | empty =>
    simp only [prod_empty, CommFam.act_one]
    exact hg.mono fun j hj => ⟨hj, fun ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i)⟩
  | insert J M hJM ih =>
    have ih' := ih fun i hi => hR₀ i (mem_insert_of_mem hi)
    rw [prod_insert hJM, CommFam.act_mul, CommFam.act_el]
    show D.DepOn _ (D.E (lo J) (hi J) _)
    by_cases hin : ∃ K ∈ M, lo K ≤ lo J ∧ hi J ≤ hi K
    · obtain ⟨K, hK, h1, h2⟩ := hin
      rw [D.E_fix ih' fun j hj => by
        by_contra hcon
        exact hj.2 ⟨K, hK, by omega, by omega⟩]
      refine ih'.mono fun j hj => ⟨hj.1, ?_⟩
      rintro ⟨K', hK', h3, h4⟩
      rcases mem_insert.1 hK' with rfl | hK'
      · exact hj.2 ⟨K, hK, by omega, by omega⟩
      · exact hj.2 ⟨K', hK', h3, h4⟩
    · push Not at hin
      have hend : ∀ K ∈ M, ¬ (lo K < lo J ∧ lo J < hi K) ∧ ¬ (lo K < hi J ∧ hi J < hi K) :=
        fun K hK => endpt_not_mem (hle J) (hlam J K) fun h => by
          have := hin K hK h.1; omega
      have hlo : lo J ∈ R₀ \ Uni lo hi M :=
        ⟨(hR₀ J (mem_insert_self _ _)).1, fun ⟨K, hK, h⟩ => (hend K hK).1 h⟩
      have hhi : hi J ∈ R₀ \ Uni lo hi M :=
        ⟨(hR₀ J (mem_insert_self _ _)).2, fun ⟨K, hK, h⟩ => (hend K hK).2 h⟩
      refine (D.dep_E (hle J) ih' hlo hhi).mono fun j hj => ?_
      refine ⟨hj.1.1, ?_⟩
      rintro ⟨K, hK, h3, h4⟩
      rcases mem_insert.1 hK with rfl | hK
      · exact hj.2 ⟨h3, h4⟩
      · exact hj.1.2 ⟨K, hK, h3, h4⟩

/-- **Locality of components.** -/
theorem dep_comp {𝓘 A : Finset ι} (hA : A ⊆ 𝓘) {R₀ : Set ℕ}
    (hR₀ : ∀ i ∈ 𝓘, lo i ∈ R₀ ∧ hi i ∈ R₀) {g : (Fin t → α) → ℂ} (hg : D.DepOn R₀ g) :
    D.DepOn (Ret lo hi 𝓘 A R₀) ((D.fam lo hi hle hlam).act ((D.fam lo hi hle hlam).comp 𝓘 A) g) := by
  set F := D.fam lo hi hle hlam with hF
  by_cases huc : ∃ i ∈ A, ∃ j ∈ 𝓘 \ A, lo j ≤ lo i ∧ hi i ≤ hi j
  · obtain ⟨i, hiA, j, hjA, h1, h2⟩ := huc
    rw [D.comp_eq_zero_of_nested hle hlam hiA hjA h1 h2, CommFam.act_zero]
    exact Driven.DepOn.zero D _
  push Not at huc
  -- Step 1: the inactive projections
  have step1 : ∀ M : Finset ι, M ⊆ 𝓘 \ A →
      D.DepOn (R₀ \ Uni lo hi M) (F.act (∏ i ∈ M, F.el i) g) := fun M hM =>
    D.dep_prod_el hle hlam M (fun i hi => hR₀ i (mem_sdiff.1 (hM hi)).1) hg
  have h1 := step1 (𝓘 \ A) subset_rfl
  have hRet : Ret lo hi 𝓘 A R₀ = R₀ \ Uni lo hi (𝓘 \ A) := by
    ext j
    constructor
    · rintro ⟨hj, hno⟩
      exact ⟨hj, fun ⟨i, hiM, h⟩ => hno i hiM h⟩
    · rintro ⟨hj, hno⟩
      exact ⟨hj, fun i hiM h => hno ⟨i, hiM, h⟩⟩
  rw [← hRet] at h1
  -- Step 2: the active factors `1 − E_I`
  have step2 : ∀ A' : Finset ι, A' ⊆ A →
      D.DepOn (Ret lo hi 𝓘 A R₀) (F.act (∏ i ∈ A', (1 - F.el i))
        (F.act (∏ i ∈ 𝓘 \ A, F.el i) g)) := by
    intro A'
    induction A' using Finset.induction_on with
    | empty => intro _; simpa using h1
    | insert J A' hJA ih =>
      intro hsub
      have hJ : J ∈ A := hsub (mem_insert_self _ _)
      have ih' := ih ((subset_insert _ _).trans hsub)
      rw [prod_insert hJA, CommFam.act_mul, CommFam.act_sub, CommFam.act_one,
        CommFam.act_el]
      refine ih'.sub ?_
      have hend : ∀ K ∈ 𝓘 \ A, ¬ (lo K < lo J ∧ lo J < hi K) ∧ ¬ (lo K < hi J ∧ hi J < hi K) :=
        fun K hK => endpt_not_mem (hle J) (hlam J K) fun h => by
          have := huc J hJ K hK h.1; omega
      have hlo : lo J ∈ Ret lo hi 𝓘 A R₀ :=
        ⟨(hR₀ J (hA hJ)).1, fun K hK h => (hend K hK).1 h⟩
      have hhi : hi J ∈ Ret lo hi 𝓘 A R₀ :=
        ⟨(hR₀ J (hA hJ)).2, fun K hK h => (hend K hK).2 h⟩
      exact (D.dep_E (hle J) ih' hlo hhi).mono Set.sdiff_subset
  have h2 := step2 A subset_rfl
  rwa [← CommFam.act_mul] at h2

end Driven

end CriticalCounting.Walks.Prop31.Top

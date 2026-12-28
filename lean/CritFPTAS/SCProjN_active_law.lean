import CritFPTAS.SCProjDefs

/-!
Proof of the SC-PROJECTION node `active_law` (`SCProjNodes.lean:854`, `projection.md:174`).

With `B = I₀ ∖ A` and `A'` the sites of `A` with no neighbour in `B`, the fiber `{I : I ∖ A = B}`
is `{B ∪ T : T ⊆ A'}` (`fiber_sum`), and the weighted sum over `T ⊆ A'` factorizes over `A`
(`powerset_prod`, from Mathlib `Finset.prod_add`).
Reused: `SCAn.Poisson.{hcΩ, hcWt, mem_indepSets_iff}`; Mathlib `Finset.prod_add`, `prod_sdiff`,
`prod_union`, `prod_ite_mem`, `sum_nbij'`, `sum_coe_sort`, `sdiff_union_inter`.
-/

noncomputable section
namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj

/-- Sum over `T ⊆ A' ⊆ A` of a product over `A` reading `z ∈ T` (Mathlib `Finset.prod_add`). -/
private lemma powerset_prod {V : Type*} [DecidableEq V] {A A' : Finset V} (hA' : A' ⊆ A)
    (w : V → ℝ) (g : V → Bool → ℝ) :
    ∑ T ∈ A'.powerset, ∏ z ∈ A, ((if z ∈ T then w z else 1) * g z (decide (z ∈ T))) =
      ∏ z ∈ A, (if z ∈ A' then w z * g z true + g z false else g z false) := by
  have hR : ∏ z ∈ A, (if z ∈ A' then w z * g z true + g z false else g z false) =
      (∏ z ∈ A \ A', g z false) * ∏ z ∈ A', (w z * g z true + g z false) := by
    rw [← prod_sdiff hA']
    congr 1
    · exact prod_congr rfl fun z hz => if_neg (mem_sdiff.1 hz).2
    · exact prod_congr rfl fun z hz => if_pos hz
  rw [hR, prod_add, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hT' : T ⊆ A' := mem_powerset.1 hT
  rw [← prod_sdiff hA', ← prod_sdiff hT']
  have e1 : ∏ z ∈ A \ A', ((if z ∈ T then w z else 1) * g z (decide (z ∈ T))) =
      ∏ z ∈ A \ A', g z false :=
    prod_congr rfl fun z hz => by
      have h : z ∉ T := fun h => (mem_sdiff.1 hz).2 (hT' h)
      rw [if_neg h, decide_eq_false h, one_mul]
  have e2 : ∏ z ∈ A' \ T, ((if z ∈ T then w z else 1) * g z (decide (z ∈ T))) =
      ∏ z ∈ A' \ T, g z false :=
    prod_congr rfl fun z hz => by
      have h : z ∉ T := (mem_sdiff.1 hz).2
      rw [if_neg h, decide_eq_false h, one_mul]
  have e3 : ∏ z ∈ T, ((if z ∈ T then w z else 1) * g z (decide (z ∈ T))) =
      ∏ z ∈ T, w z * g z true :=
    prod_congr rfl fun z hz => by rw [if_pos hz, decide_eq_true hz]
  rw [e1, e2, e3]
  ring

/-- The fiber `{I : I ∖ A = I₀ ∖ A}` is `{(I₀ ∖ A) ∪ T : T ⊆ A'}` (`SCProjNodes.lean:854`). -/
private lemma fiber_sum {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (A : Finset V) (hAS : A ⊆ S) (hA : ∀ z ∈ A, ∀ w ∈ A, ¬ G.Adj z w)
    (I₀ : hcΩ G S) (F : Finset V → ℝ) :
    ∑ I : hcΩ G S, (if I.1 \ A = I₀.1 \ A then F I.1 else 0) =
      ∑ T ∈ (A.filter fun z => ∀ w ∈ I₀.1 \ A, ¬ G.Adj z w).powerset, F (I₀.1 \ A ∪ T) := by
  obtain ⟨hI₀S, hI₀I⟩ := (mem_indepSets_iff G).1 I₀.2
  have e1 : ∑ I : hcΩ G S, (if I.1 \ A = I₀.1 \ A then F I.1 else 0) =
      ∑ I ∈ CritFPTAS.indepSets G S, (if I \ A = I₀.1 \ A then F I else 0) :=
    Finset.sum_coe_sort (CritFPTAS.indepSets G S) (fun I => if I \ A = I₀.1 \ A then F I else 0)
  rw [e1, ← sum_filter]
  refine sum_nbij' (fun I => I ∩ A) (fun T => I₀.1 \ A ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨hIS, hIB⟩ := mem_filter.1 hI
    obtain ⟨-, hII⟩ := (mem_indepSets_iff G).1 hIS
    refine mem_powerset.2 fun z hz => ?_
    obtain ⟨hzI, hzA⟩ := mem_inter.1 hz
    refine mem_filter.2 ⟨hzA, fun w hw => hII z hzI w ?_⟩
    rw [← hIB] at hw
    exact (mem_sdiff.1 hw).1
  · intro T hT
    have hT' := mem_powerset.1 hT
    have hTA : T ⊆ A := hT'.trans (filter_subset _ _)
    refine mem_filter.2 ⟨(mem_indepSets_iff G).2
      ⟨union_subset (sdiff_subset.trans hI₀S) (hTA.trans hAS), ?_⟩, ?_⟩
    · intro x hx y hy
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact hI₀I x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1
      · exact fun h => (mem_filter.1 (hT' hy)).2 x hx h.symm
      · exact (mem_filter.1 (hT' hx)).2 y hy
      · exact hA x (hTA hx) y (hTA hy)
    · ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hxA⟩
        · exact h
        · exact absurd (hTA h) hxA
      · intro h
        exact ⟨Or.inl h, h.2⟩
  · intro I hI
    obtain ⟨-, hIB⟩ := mem_filter.1 hI
    rw [← hIB, sdiff_union_inter]
  · intro T hT
    have hTA : T ⊆ A := (mem_powerset.1 hT).trans (filter_subset _ _)
    ext x
    simp only [mem_inter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨h | h, hxA⟩
      · exact absurd hxA h.2
      · exact h
    · intro h
      exact ⟨Or.inr h, hTA h⟩
  · intro I hI
    obtain ⟨-, hIB⟩ := mem_filter.1 hI
    rw [← hIB, sdiff_union_inter]

/-- **Node ACTIVE-LAW** (`SCProjNodes.lean:849`, `projection.md:174`), proved verbatim. -/
theorem active_law_proof {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ v ∈ S, 0 < lam v) (A : Finset V) (hAS : A ⊆ S)
    (hA : ∀ z ∈ A, ∀ w ∈ A, ¬ G.Adj z w) (I₀ : hcΩ G S) (f : V → Bool → ℝ) :
    ∑ I : hcΩ G S, (if I.1 \ A = I₀.1 \ A then hcWt G S lam I * ∏ z ∈ A, f z (decide (z ∈ I.1))
        else 0) =
      (∑ I : hcΩ G S, if I.1 \ A = I₀.1 \ A then hcWt G S lam I else 0) *
        ∏ z ∈ A, (let π := if ∀ w ∈ I₀.1 \ A, ¬ G.Adj z w then lam z / (1 + lam z) else 0
          (1 - π) * f z false + π * f z true) := by
  set A' := A.filter fun z => ∀ w ∈ I₀.1 \ A, ¬ G.Adj z w with hA'def
  have hA'A : A' ⊆ A := filter_subset _ _
  have key : ∀ g : V → Bool → ℝ,
      ∑ I : hcΩ G S, (if I.1 \ A = I₀.1 \ A then
          hcWt G S lam I * ∏ z ∈ A, g z (decide (z ∈ I.1)) else 0) =
        (∏ v ∈ I₀.1 \ A, lam v) *
          ∏ z ∈ A, (if z ∈ A' then lam z * g z true + g z false else g z false) := by
    intro g
    refine (fiber_sum G A hAS hA I₀
      (fun J => (∏ v ∈ J, lam v) * ∏ z ∈ A, g z (decide (z ∈ J)))).trans ?_
    rw [← powerset_prod hA'A lam g, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have hTA : T ⊆ A := (mem_powerset.1 hT).trans hA'A
    have hdisj : Disjoint (I₀.1 \ A) T :=
      disjoint_left.2 fun x hx hxT => (mem_sdiff.1 hx).2 (hTA hxT)
    have hg : ∏ z ∈ A, g z (decide (z ∈ I₀.1 \ A ∪ T)) = ∏ z ∈ A, g z (decide (z ∈ T)) :=
      prod_congr rfl fun z hz => by
        have : z ∉ I₀.1 \ A := fun h => (mem_sdiff.1 h).2 hz
        simp only [mem_union, this, false_or]
    have hl : ∏ v ∈ T, lam v = ∏ z ∈ A, (if z ∈ T then lam z else 1) := by
      rw [prod_ite_mem, inter_eq_right.2 hTA]
    rw [prod_union hdisj, hg, hl, prod_mul_distrib]
    ring
  have k1 := key (fun _ _ => 1)
  simp only [prod_const_one, mul_one] at k1
  rw [key f, k1, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun z hz => ?_
  by_cases hw : ∀ w ∈ I₀.1 \ A, ¬ G.Adj z w
  · have hzA' : z ∈ A' := mem_filter.2 ⟨hz, hw⟩
    have h1 : (1 + lam z) ≠ 0 := by linarith [hlam z (hAS hz)]
    simp only [if_pos hzA', if_pos hw]
    field_simp
    ring
  · have hzA' : z ∉ A' := fun h => hw (mem_filter.1 h).2
    simp only [if_neg hzA', if_neg hw]
    ring

end CritFPTAS.SC.Proj.N

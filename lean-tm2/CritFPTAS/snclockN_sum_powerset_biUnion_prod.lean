import CritFPTAS.SCClockAPI

/-!
# snclock node `sum_powerset_biUnion_prod` (C37-BLOCK, review item 2)

Proof of the frozen statement `CritFPTAS.SCClock.sum_powerset_biUnion_prod`
(`SCClockNodes.lean` l. 116; design log `reports/SCCLOCK-design.md` §10.3): for pairwise disjoint
blocks `B_i` (`i ∈ J`),
`∑_{N ⊆ ⋃_{i ∈ J} B_i} ∏_{i ∈ J} h_i(N ∩ B_i) = ∏_{i ∈ J} ∑_{N_i ⊆ B_i} h_i(N_i)`.

Source: `clocks.md` §10.1, "Denote the joint record law by `ν` and the product of its block marginals
on `B_i` by `π`"; §10.2, "Under `π`, the variables `g_i` … are independent".

Node-file convention (§10.2): namespace `CritFPTAS.SCClock.N`, main theorem
`N.sum_powerset_biUnion_prod` with the frozen binders and conclusion copied verbatim (no `may_assume`,
so no `H_` hypotheses). `N.sum_powerset_biUnion_prod_proof` is the same statement under the name
requested by the round-1 task text. Helpers are prefixed `sum_powerset_biUnion_prod_`.

Proof: induction on `J`; the step is the two-block lemma
`∑_{N ⊆ X ∪ Y} F(N ∩ X)(N ∩ Y) = ∑_{A ⊆ X} ∑_{B ⊆ Y} F A B` for disjoint `X, Y` (bijection
`N ↦ (N ∩ X, N ∩ Y)`, inverse `(A, B) ↦ A ∪ B`), with `X = B_j`, `Y = ⋃_{i ∈ J'} B_i`, and
`N ∩ B_i = (N ∩ Y) ∩ B_i` for `i ∈ J'`. No hypotheses beyond the frozen ones; standard axioms.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset

/-- **Two-block lemma.** For disjoint `X, Y`, a sum over the subsets of `X ∪ Y` of a function of the
two traces splits as a double sum over the subsets of `X` and of `Y`. -/
theorem sum_powerset_biUnion_prod_two_block {V : Type*} [DecidableEq V] {X Y : Finset V}
    (hXY : Disjoint X Y) (F : Finset V → Finset V → ℝ) :
    ∑ N ∈ (X ∪ Y).powerset, F (N ∩ X) (N ∩ Y) =
      ∑ A ∈ X.powerset, ∑ B ∈ Y.powerset, F A B := by
  rw [← sum_product' (f := F)]
  refine sum_nbij' (fun N => (N ∩ X, N ∩ Y)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro N _
    simp only [mem_product, mem_powerset]
    exact ⟨inter_subset_right, inter_subset_right⟩
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    simp only [mem_powerset]
    exact union_subset_union hp.1 hp.2
  · intro N hN
    simp only [mem_powerset] at hN
    show N ∩ X ∪ N ∩ Y = N
    rw [← inter_union_distrib_left, inter_eq_left.mpr hN]
  · rintro ⟨A, B⟩ hp
    simp only [mem_product, mem_powerset] at hp
    obtain ⟨hA, hB⟩ := hp
    have hBX : B ∩ X = ∅ := by
      rw [← disjoint_iff_inter_eq_empty]
      exact hXY.symm.mono_left hB
    have hAY : A ∩ Y = ∅ := by
      rw [← disjoint_iff_inter_eq_empty]
      exact hXY.mono_left hA
    show ((A ∪ B) ∩ X, (A ∪ B) ∩ Y) = (A, B)
    rw [union_inter_distrib_right, union_inter_distrib_right, hBX, hAY, union_empty, empty_union,
      inter_eq_left.mpr hA, inter_eq_left.mpr hB]
  · intro N _
    rfl

/-- **Powerset of a disjoint union** (node `sum_powerset_biUnion_prod`, frozen statement verbatim):
for pairwise disjoint blocks, `∑_{N ⊆ ⋃ B_i} ∏_i h_i(N ∩ B_i) = ∏_i ∑_{N_i ⊆ B_i} h_i(N_i)`.

Source: `clocks.md` §10.1, "Denote the joint record law by `ν` and the product of its block marginals
on `B_i` by `π`"; §10.2, "Under `π`, the variables `g_i` … are independent". -/
theorem sum_powerset_biUnion_prod {V : Type*} [DecidableEq V] {ι : Type*} (J : Finset ι)
    (Bs : ι → Finset V) (hdisj : (J : Set ι).PairwiseDisjoint Bs) (h : ι → Finset V → ℝ) :
    ∑ N ∈ (J.biUnion Bs).powerset, ∏ i ∈ J, h i (N ∩ Bs i) =
      ∏ i ∈ J, ∑ N ∈ (Bs i).powerset, h i N := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J' hj ih =>
    have hdisj' : (J' : Set ι).PairwiseDisjoint Bs :=
      hdisj.subset (by rw [coe_insert]; exact Set.subset_insert _ _)
    have hjY : Disjoint (Bs j) (J'.biUnion Bs) := by
      rw [disjoint_biUnion_right]
      intro i hi
      have hij : j ≠ i := fun e => hj (e ▸ hi)
      exact hdisj (by simp) (by simp [hi]) hij
    rw [biUnion_insert]
    have hcongr : ∀ N ∈ (Bs j ∪ J'.biUnion Bs).powerset,
        ∏ i ∈ insert j J', h i (N ∩ Bs i) =
          (fun A B => h j A * ∏ i ∈ J', h i (B ∩ Bs i)) (N ∩ Bs j) (N ∩ J'.biUnion Bs) := by
      intro N _
      rw [prod_insert hj]
      show h j (N ∩ Bs j) * ∏ i ∈ J', h i (N ∩ Bs i) =
        h j (N ∩ Bs j) * ∏ i ∈ J', h i ((N ∩ J'.biUnion Bs) ∩ Bs i)
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [inter_assoc, inter_eq_right.mpr (subset_biUnion_of_mem Bs hi)]
    rw [sum_congr rfl hcongr,
      sum_powerset_biUnion_prod_two_block hjY (fun A B => h j A * ∏ i ∈ J', h i (B ∩ Bs i))]
    rw [prod_insert hj, ← ih hdisj', sum_mul]
    refine sum_congr rfl fun A _ => ?_
    rw [mul_sum]

/-- The node statement under the name requested by the round-1 task text (type verbatim the frozen
statement of `sum_powerset_biUnion_prod`). -/
theorem sum_powerset_biUnion_prod_proof {V : Type*} [DecidableEq V] {ι : Type*} (J : Finset ι)
    (Bs : ι → Finset V) (hdisj : (J : Set ι).PairwiseDisjoint Bs) (h : ι → Finset V → ℝ) :
    ∑ N ∈ (J.biUnion Bs).powerset, ∏ i ∈ J, h i (N ∩ Bs i) =
      ∏ i ∈ J, ∑ N ∈ (Bs i).powerset, h i N := by
  exact sum_powerset_biUnion_prod J Bs hdisj h

end CritFPTAS.SCClock.N

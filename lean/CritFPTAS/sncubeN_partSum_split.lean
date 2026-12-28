import CritFPTAS.SCCubeDefsPlace

/-!
# SNCUBE round 1, node PS-SPLIT: `PlacementSys.partSum_split`

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10 (node 8, leaf, no `may_assume`).
Frozen statement: `SCCubePlace.lean:61` (`CritFPTAS.SCCube.PlacementSys.partSum_split`).

Source (`proof/placement.md:23–29`): "To see this separate terms containing `C`, then delete its
incompatible items one at a time from the denominator list." and "Fix the selected items in `𝓑`.
The remaining items are deleted only by `X` and the supports of these selected items."

Proof: group the allowed placements `A ⊆ L` by `B' = A ∩ B` (`Finset.sum_fiberwise_of_maps_to`);
in the fibre of `B'` the map `A ↦ A ∖ B` is a bijection (`Finset.sum_nbij'`, inverse
`A' ↦ B' ∪ A'`) onto the allowed placements of the items of `L ∖ B` conflicting with no member of
`B'`, and `∏_A a = (∏_{A∩B} a)(∏_{A∖B} a)` (`Finset.prod_inter_mul_prod_sdiff`).  Allowedness of
`B' ∪ A'` uses `S.conflict_symm`.

Contents: `PlacementSys.partSum_split_node` (template signature, `SCCubeNodeTemplates.lean`) and
`PlacementSys.partSum_split_proof` (the same statement under the task's name).  Imports only the
sorry-free `SCCubeDefsPlace`.  Helpers live in `CritFPTAS.SCCube.N_partSum_split`.
-/

namespace CritFPTAS.SCCube

open Finset

namespace N_partSum_split

variable {Site Item : Type*} [DecidableEq Site]
variable (S : PlacementSys Site Item)

/-- A subset of an allowed placement is allowed. -/
theorem allowed_mono {A A' : Finset Item} (hA : S.Allowed A) (h : A' ⊆ A) : S.Allowed A' :=
  fun C hC C' hC' hne => hA C (h hC) C' (h hC') hne

/-- The union of two allowed placements with no cross conflict (in the direction
`A'`-item vs `B'`-item) is allowed; the other direction is supplied by `S.conflict_symm`. -/
theorem allowed_union [DecidableEq Item] {B' A' : Finset Item} (hB' : S.Allowed B') (hA' : S.Allowed A')
    (hx : ∀ C ∈ A', ∀ C' ∈ B', ¬ S.conflict C C') : S.Allowed (B' ∪ A') := by
  intro C hC C' hC' hne
  rcases Finset.mem_union.1 hC with hC | hC <;> rcases Finset.mem_union.1 hC' with hC' | hC'
  · exact hB' C hC C' hC' hne
  · exact fun hc => hx C' hC' C hC (S.conflict_symm C C' hc)
  · exact hx C hC C' hC'
  · exact hA' C hC C' hC' hne

end N_partSum_split

namespace PlacementSys

variable {Site Item : Type*} [Fintype Site] [DecidableEq Site] [Fintype Item] [DecidableEq Item]
variable (S : PlacementSys Site Item)

-- `[Fintype Site]` is part of the frozen signature (same `variable` lines as the skeleton).
set_option linter.unusedSectionVars false in
open Classical in
/-- **Node PS-SPLIT** (template signature; frozen statement `PlacementSys.partSum_split`,
`placement.md:23–29`). -/
theorem partSum_split_node (a : Item → ℂ) (L B : Finset Item) :
    S.partSum a L = ∑ B' ∈ (L ∩ B).powerset.filter S.Allowed,
      (∏ C ∈ B', a C) *
        S.partSum a ((L \ B).filter (fun C => ∀ C' ∈ B', ¬ S.conflict C C')) := by
  unfold partSum
  -- group the allowed `A ⊆ L` by `A ∩ B`
  have hmaps : ∀ A ∈ L.powerset.filter S.Allowed,
      A ∩ B ∈ (L ∩ B).powerset.filter S.Allowed := by
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    exact ⟨Finset.inter_subset_inter_right hA.1,
      N_partSum_split.allowed_mono S hA.2 Finset.inter_subset_left⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun B' hB' => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hB'
  obtain ⟨hB'LB, hB'al⟩ := hB'
  have hB'B : B' ⊆ B := hB'LB.trans Finset.inter_subset_right
  have hB'L : B' ⊆ L := hB'LB.trans Finset.inter_subset_left
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun A => A \ B) (fun A' => B' ∪ A') ?_ ?_ ?_ ?_ ?_
  · -- `A ↦ A ∖ B` lands in the allowed placements of the non-conflicting items of `L ∖ B`
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    obtain ⟨⟨hAL, hAal⟩, hAB⟩ := hA
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun C hC => ?_, N_partSum_split.allowed_mono S hAal Finset.sdiff_subset⟩
    have hC' := Finset.mem_sdiff.1 hC
    refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hAL hC'.1, hC'.2⟩, fun C' hC'B' => ?_⟩
    rw [← hAB] at hC'B'
    have hC'' := Finset.mem_inter.1 hC'B'
    exact hAal C hC'.1 C' hC''.1 (fun h => hC'.2 (h ▸ hC''.2))
  · -- `A' ↦ B' ∪ A'` lands in the fibre of `B'`
    intro A' hA'
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA'
    obtain ⟨hA'sub, hA'al⟩ := hA'
    have hA'LB : ∀ C ∈ A', C ∈ L ∧ C ∉ B := fun C hC =>
      Finset.mem_sdiff.1 (Finset.mem_filter.1 (hA'sub hC)).1
    have hA'x : ∀ C ∈ A', ∀ C' ∈ B', ¬ S.conflict C C' := fun C hC =>
      (Finset.mem_filter.1 (hA'sub hC)).2
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨Finset.union_subset hB'L fun C hC => (hA'LB C hC).1,
      N_partSum_split.allowed_union S hB'al hA'al hA'x⟩, ?_⟩
    ext C
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hC | hC, hCB⟩
      · exact hC
      · exact absurd hCB (hA'LB C hC).2
    · intro hC
      exact ⟨Or.inl hC, hB'B hC⟩
  · -- left inverse: `B' ∪ (A ∖ B) = A` on the fibre
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    obtain ⟨-, hAB⟩ := hA
    rw [← hAB]
    rw [Finset.union_comm]; exact Finset.sdiff_union_inter A B
  · -- right inverse: `(B' ∪ A') ∖ B = A'`
    intro A' hA'
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA'
    have hA'B : ∀ C ∈ A', C ∉ B := fun C hC =>
      (Finset.mem_sdiff.1 (Finset.mem_filter.1 (hA'.1 hC)).1).2
    ext C
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hC | hC, hCB⟩
      · exact absurd (hB'B hC) hCB
      · exact hC
    · intro hC
      exact ⟨Or.inr hC, hA'B C hC⟩
  · -- the weights split
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    obtain ⟨-, hAB⟩ := hA
    rw [← hAB]
    exact (Finset.prod_inter_mul_prod_sdiff A B a).symm

set_option linter.unusedSectionVars false in
open Classical in
/-- **Node PS-SPLIT** under the task's name: the type is verbatim the frozen statement of
`PlacementSys.partSum_split` (`SCCubePlace.lean:61`). -/
theorem partSum_split_proof (a : Item → ℂ) (L B : Finset Item) :
    S.partSum a L = ∑ B' ∈ (L ∩ B).powerset.filter S.Allowed,
      (∏ C ∈ B', a C) *
        S.partSum a ((L \ B).filter (fun C => ∀ C' ∈ B', ¬ S.conflict C C')) :=
  S.partSum_split_node a L B

end PlacementSys

end CritFPTAS.SCCube

import CritFPTAS.SCHeatDefs

/-!
# SC-HEAT node `cfg_split` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §10.3, §11.2–§11.3. This
file proves the frozen statement `CritFPTAS.SCHeat.cfg_split` of `SCHeatNodes.lean` (restated
verbatim below as `CritFPTAS.SCHeat.N.cfg_split`, and again as `CritFPTAS.SCHeat.cfg_split_proof`).
Its `may_assume` list is empty, so the proof takes no hypothesis. It does **not** import
`SCHeatNodes`.

Proof (Gibbs factorization across the single cross edge `(v.dropLast, v)`):
* `cfg_split_cross`: an edge of `treeG α` from `x ∈ subtree S v` to a free site `y ∉ subtree S v`
  is `x = v`, `y = v.dropLast` (and `v ≠ []`) — `List.prefix_concat_iff`, `List.IsPrefix.trans`.
* Both sides are rewritten as finset sums over `indepSets` (`Finset.sum_coe_sort`); the right side
  becomes a sum over the sigma finset of pairs (outside configuration `A`, compatible inside
  configuration `B`) (`Finset.sum_sigma`), where the fibre is `indepSets (T.erase v)` when
  `v ≠ [] ∧ v.dropLast ∈ A`, and `indepSets T` otherwise.
* The reindexing `I ↦ ⟨I \ T, I ∩ T⟩`, `⟨A, B⟩ ↦ A ∪ B` (`Finset.sum_nbij'`,
  `Finset.sdiff_union_inter`), and the weight split `Finset.prod_inter_mul_prod_sdiff`.

Reused: `CritFPTAS.SCAn.Poisson.mem_indepSets_iff`, `Finset.sum_coe_sort`, `Finset.sum_sigma`,
`Finset.sum_nbij'`, `Finset.sdiff_union_inter`, `Finset.prod_inter_mul_prod_sdiff`,
`Finset.subset_erase`, `List.prefix_concat_iff`, `List.dropLast_concat_getLast`,
`List.dropLast_concat`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The only edge of `treeG α` leaving the subtree of `v` towards a free site is `(v, v.dropLast)`. -/
lemma cfg_split_cross {S : Finset (List α)} {v x y : List α} (hx : x ∈ subtree S v)
    (hy : y ∉ subtree S v) (hyS : y ∈ S) (hxy : (treeG α).Adj x y) :
    x = v ∧ v ≠ [] ∧ y = v.dropLast := by
  simp only [subtree, mem_filter] at hx hy
  have hvy : ¬ v <+: y := fun h => hy ⟨hyS, h⟩
  have hxy' : (∃ i, y = x ++ [i]) ∨ (∃ i, x = y ++ [i]) := hxy
  rcases hxy' with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact absurd (hx.2.trans (List.prefix_append x [i])) hvy
  · rcases List.prefix_concat_iff.1 hx.2 with h | h
    · subst h
      exact ⟨rfl, by simp, by simp⟩
    · exact absurd h hvy

/-- A nonempty word is adjacent to its parent. -/
lemma cfg_split_adj_parent {v : List α} (hv : v ≠ []) : (treeG α).Adj v.dropLast v :=
  Or.inl ⟨v.getLast hv, (List.dropLast_concat_getLast hv).symm⟩

/-- Independent subsets of `T.erase v` are the independent subsets of `T` avoiding `v`. -/
lemma cfg_split_mem_erase {T B : Finset (List α)} {v : List α} :
    B ∈ indepSets (treeG α) (T.erase v) ↔ B ∈ indepSets (treeG α) T ∧ v ∉ B := by
  rw [mem_indepSets_iff, mem_indepSets_iff, Finset.subset_erase]
  tauto

end Helpers

/-- **Gibbs factorization at a vertex** (node `cfg_split`; v2). heat.md §1, (H3): "This follows by
splitting according to the spin at `v`"; (H5): "This follows by conditioning off the leaf in the
tree truncated at that level"; (H9): "By the Markov property". The only edge between the subtree of
`v` and the rest of the tree is `(par(v), v)`, so a configuration of `S` is a configuration outside
the subtree of `v` together with a configuration of the subtree that avoids `v` when `par(v)` is
occupied, and the hard-core weight is the product. No hypothesis on `S`, `v` or the activities. -/
theorem cfg_split {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ) :
    ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
      ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
        (if v ≠ [] ∧ v.dropLast ∈ I.1 then
          ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
        else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1) := by
  set T := subtree S v with hTdef
  have hTS : T ⊆ S := Finset.filter_subset _ _
  -- the fibre over an outside configuration
  let t : Finset (List α) → Finset (Finset (List α)) := fun A =>
    if v ≠ [] ∧ v.dropLast ∈ A then indepSets (treeG α) (T.erase v) else indepSets (treeG α) T
  have hmem_t : ∀ A B : Finset (List α), B ∈ t A ↔
      B ∈ indepSets (treeG α) T ∧ (v ≠ [] ∧ v.dropLast ∈ A → v ∉ B) := by
    intro A B
    simp only [t]
    split_ifs with hc
    · rw [cfg_split_mem_erase]
      exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 hc⟩⟩
    · exact ⟨fun h => ⟨h, fun h' => absurd h' hc⟩, fun h => h.1⟩
  -- the left side as a finset sum
  have hL : ∑ I : Cfg S, wt S lam I * F (I.1 \ T) (I.1 ∩ T) =
      ∑ I ∈ indepSets (treeG α) S, (∏ x ∈ I, lam x) * F (I \ T) (I ∩ T) :=
    Finset.sum_coe_sort (indepSets (treeG α) S) (fun I => (∏ x ∈ I, lam x) * F (I \ T) (I ∩ T))
  -- the right side as a sum over the sigma finset of compatible pairs
  have hR : ∀ I : Cfg (S \ T), wt (S \ T) lam I * (if v ≠ [] ∧ v.dropLast ∈ I.1 then
      ∑ J : Cfg (T.erase v), wt (T.erase v) lam J * F I.1 J.1
      else ∑ J : Cfg T, wt T lam J * F I.1 J.1) =
      ∑ B ∈ t I.1, (∏ x ∈ I.1, lam x) * ((∏ x ∈ B, lam x) * F I.1 B) := by
    intro I
    rw [← Finset.mul_sum]
    congr 1
    simp only [t]
    split_ifs
    · exact Finset.sum_coe_sort (indepSets (treeG α) (T.erase v))
        (fun B => (∏ x ∈ B, lam x) * F I.1 B)
    · exact Finset.sum_coe_sort (indepSets (treeG α) T) (fun B => (∏ x ∈ B, lam x) * F I.1 B)
  have hRs : ∑ I : Cfg (S \ T), wt (S \ T) lam I * (if v ≠ [] ∧ v.dropLast ∈ I.1 then
      ∑ J : Cfg (T.erase v), wt (T.erase v) lam J * F I.1 J.1
      else ∑ J : Cfg T, wt T lam J * F I.1 J.1) =
      ∑ p ∈ (indepSets (treeG α) (S \ T)).sigma t,
        (∏ x ∈ p.1, lam x) * ((∏ x ∈ p.2, lam x) * F p.1 p.2) := by
    rw [Finset.sum_sigma, Finset.sum_congr rfl (fun I (_ : I ∈ univ) => hR I)]
    exact Finset.sum_coe_sort (indepSets (treeG α) (S \ T))
      (fun A => ∑ B ∈ t A, (∏ x ∈ A, lam x) * ((∏ x ∈ B, lam x) * F A B))
  rw [hL, hRs]
  refine Finset.sum_nbij' (fun I => (⟨I \ T, I ∩ T⟩ : (_ : Finset (List α)) × Finset (List α)))
    (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · -- the split of an independent set is a compatible pair
    intro I hI
    obtain ⟨hIS, hII⟩ := (mem_indepSets_iff (treeG α)).1 hI
    rw [Finset.mem_sigma]
    refine ⟨(mem_indepSets_iff (treeG α)).2 ⟨Finset.sdiff_subset_sdiff hIS le_rfl,
      fun x hx y hy => hII x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1⟩, ?_⟩
    rw [hmem_t]
    refine ⟨(mem_indepSets_iff (treeG α)).2 ⟨Finset.inter_subset_right,
      fun x hx y hy => hII x (Finset.mem_inter.1 hx).1 y (Finset.mem_inter.1 hy).1⟩, ?_⟩
    rintro ⟨hv, hpar⟩ hvI
    exact hII _ (Finset.mem_sdiff.1 hpar).1 _ (Finset.mem_inter.1 hvI).1 (cfg_split_adj_parent hv)
  · -- the union of a compatible pair is independent
    rintro ⟨A, B⟩ hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨hA, hB⟩ := hp
    rw [hmem_t] at hB
    obtain ⟨hB, hcomp⟩ := hB
    obtain ⟨hAS, hAI⟩ := (mem_indepSets_iff (treeG α)).1 hA
    obtain ⟨hBT, hBI⟩ := (mem_indepSets_iff (treeG α)).1 hB
    have hAout : ∀ x ∈ A, x ∈ S ∧ x ∉ T := fun x hx => Finset.mem_sdiff.1 (hAS hx)
    -- a cross edge between `B ⊆ T` and `A ⊆ S \ T` is impossible
    have hcross : ∀ x ∈ B, ∀ y ∈ A, ¬ (treeG α).Adj x y := by
      intro x hx y hy hxy
      obtain ⟨rfl, hv, rfl⟩ := cfg_split_cross (hBT hx) (hAout y hy).2 (hAout y hy).1 hxy
      exact hcomp ⟨hv, hy⟩ hx
    refine (mem_indepSets_iff (treeG α)).2 ⟨Finset.union_subset (fun x hx => (hAout x hx).1)
      (hBT.trans hTS), ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hxA | hxB <;> rcases Finset.mem_union.1 hy with hyA | hyB
    · exact hAI x hxA y hyA hxy
    · exact hcross y hyB x hxA hxy.symm
    · exact hcross x hxB y hyA hxy
    · exact hBI x hxB y hyB hxy
  · -- left inverse
    intro I _
    exact Finset.sdiff_union_inter I T
  · -- right inverse
    rintro ⟨A, B⟩ hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨hA, hB⟩ := hp
    rw [hmem_t] at hB
    have hAT : ∀ x ∈ A, x ∉ T := fun x hx =>
      (Finset.mem_sdiff.1 (((mem_indepSets_iff (treeG α)).1 hA).1 hx)).2
    have hBT : B ⊆ T := ((mem_indepSets_iff (treeG α)).1 hB.1).1
    have h1 : (A ∪ B) \ T = A := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxT⟩
        · exact hx
        · exact absurd (hBT hx) hxT
      · intro hx
        exact ⟨Or.inl hx, hAT x hx⟩
    have h2 : (A ∪ B) ∩ T = B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxT⟩
        · exact absurd hxT (hAT x hx)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hBT hx⟩
    show (⟨(A ∪ B) \ T, (A ∪ B) ∩ T⟩ : (_ : Finset (List α)) × Finset (List α)) = ⟨A, B⟩
    rw [h1, h2]
  · -- the weight factorizes
    intro I _
    show (∏ x ∈ I, lam x) * F (I \ T) (I ∩ T) =
      (∏ x ∈ I \ T, lam x) * ((∏ x ∈ I ∩ T, lam x) * F (I \ T) (I ∩ T))
    rw [← Finset.prod_inter_mul_prod_sdiff I T lam]
    ring

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **Gibbs factorization at a vertex** (node `cfg_split`; v2), under the name requested by the
prover task: verbatim the frozen statement of `CritFPTAS.SCHeat.cfg_split` (`SCHeatNodes.lean`);
proof `CritFPTAS.SCHeat.N.cfg_split`. heat.md §1, (H3): "This follows by splitting according to
the spin at `v`"; (H5): "This follows by conditioning off the leaf in the tree truncated at that
level"; (H9): "By the Markov property". -/
theorem cfg_split_proof {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ) :
    ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
      ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
        (if v ≠ [] ∧ v.dropLast ∈ I.1 then
          ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
        else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1) :=
  N.cfg_split S lam v F

end CritFPTAS.SCHeat

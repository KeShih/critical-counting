import CritFPTAS.SCHeatDefs

/-!
# SC-HEAT node `h9` — proof (node file, round 1)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§11 plan, §12 log). This
file proves the frozen statement `CritFPTAS.SCHeat.h9` of `SCHeatNodes.lean` (restated verbatim
below as `CritFPTAS.SCHeat.N.h9`, and under the workflow name `CritFPTAS.SCHeat.h9_proof`).
**No hypothesis is taken:** the `may_assume` entries `cfg_split` and `tree_rec` are not needed (the
level split below replaces `cfg_split`, and the leaf message is computed directly). It does **not**
import `SCHeatNodes`. Sorry-free.

Source, heat.md (H9): "Now set `M_l=E[σ_o|B_l]` … Conditional on `B_{l+1}`, use (H2) for the
truncated tree to level `l` with the lower pins fixed. Its active level-`l` sites have parameters
`p_s=λ_s/(1+λ_s)` at a vacant parent. Level-`l` vacancies forced by the pins give zero terms. By
the Markov property, `M_l−M_{l+1}=Σ_{|s|=l}a_sD_s−Σ_{|s|=l}a_sp_s(σ_{par(s)}−E[σ_{par(s)}|B_l])`."

Proof. Fix `I`, `β = B_l(I)`, `β' = B_{l+1}(I)`, `T = trunc1 S l β'`.
* **Level split** (`h9_split`): an independent set of `S` is a pair (independent set `K` of the
  sites of depth `≤ l`, independent set `J` of the sites of depth `> l`) such that no occupied
  level-`(l+1)` site of `J` has its parent in `K`; the weight is the product.
* **Markov property, level `l`** (`h9_num_low`, `h9_low`): for a test `g` of the sites of depth
  `≤ l`, the `B_l = β` numerator of `S` is the one of the depth-`≤ l` part times a factor depending on
  `β` only; the depth-`≤ l` configurations with `B_l = β` are exactly those of `T`. Hence
  `E_S[g | B_l = β] = E_T[g | B_l = β]` (`g = σ_o`, `g = σ_{par(s)}`).
* **Markov property, level `l+1`** (`h9_num_high`, `h9_high`): `E_S[g | B_{l+1} = β'] = E_T[g]`;
  at `g = σ_o` this is `occMsg T lam []`. So `M_l − M_{l+1}` is the left side of the hypothesis
  `ha` (at `β'`, `β`).
* **Leaves of `T`** (`h9_occMsg_leaf`, `h9_hD_free`): a level-`l` site `s ∈ T` has `p_s = λ_s/(1+λ_s)`
  and no occupied child, so `D_s = σ_s − p_s(1 − σ_{par(s)})` and the `s`-term of the right side is
  `a_s E_T[Y_s | B_l = β]`.
* **Forced vacancies** (`h9_occMsg_of_not_mem`, `h9_hD_blocked`): a level-`l` site `s ∉ T` has an
  occupied child, so `D_s = 0` and `p^T_s = 0`; its term is `0`.

Reused: `CritFPTAS.SCAn.Poisson.mem_indepSets_iff`; `SCHeatDefs.occMsg_nil`; Mathlib/core
`Finset.sum_coe_sort`, `Finset.sum_sigma`, `Finset.sum_nbij'`, `Finset.filter_union_filter_not_eq`,
`Finset.filter_union`, `Finset.filter_true_of_mem`, `Finset.filter_false_of_mem`,
`Finset.prod_union`, `Finset.sum_subset`, `Finset.sum_filter`, `Finset.sum_ite_mem`,
`Finset.sum_pos'`, `Finset.sum_pair`, `Finset.subset_singleton_iff`, `mul_div_mul_right`,
`right_ne_zero_of_mul`, `mul_div_cancel_right₀`, `List.dropLast_concat_getLast`,
`List.length_dropLast`, `List.IsPrefix.eq_of_length`, `List.IsPrefix.length_le`. The level split
follows the pattern of the `cfg_split` node proof (sigma reindexing by `Finset.sum_nbij'`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A nonempty word is adjacent to its parent. -/
private lemma h9_adj_parent {v : List α} (hv : v ≠ []) : (treeG α).Adj v.dropLast v :=
  Or.inl ⟨v.getLast hv, (List.dropLast_concat_getLast hv).symm⟩

/-- The only edges between depth `≤ l` and depth `> l` join a level-`l` word to its children. -/
private lemma h9_cross {l : ℕ} {x y : List α} (hx : x.length ≤ l) (hy : ¬ y.length ≤ l)
    (hxy : (treeG α).Adj x y) : y.length = l + 1 ∧ y.dropLast = x := by
  have hxy' : (∃ i, y = x ++ [i]) ∨ (∃ i, x = y ++ [i]) := hxy
  rcases hxy' with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp only [List.length_append, List.length_singleton] at hy ⊢
    exact ⟨by omega, by simp⟩
  · simp only [List.length_append, List.length_singleton] at hx
    omega

/-- **Level split.** An independent set of `S` is a pair (independent set of the sites of depth
`≤ l`, independent set of the sites of depth `> l`) with no occupied level-`(l+1)` site whose
parent is occupied. -/
private lemma h9_split (S : Finset (List α)) (l : ℕ) (F : Finset (List α) → ℝ) :
    ∑ I ∈ indepSets (treeG α) S, F I =
      ∑ K ∈ indepSets (treeG α) (S.filter (fun v => v.length ≤ l)),
        ∑ J ∈ (indepSets (treeG α) (S.filter (fun v => ¬ v.length ≤ l))).filter
          (fun J => ∀ t ∈ J, t.length = l + 1 → t.dropLast ∉ K), F (K ∪ J) := by
  rw [← Finset.sum_sigma (indepSets (treeG α) (S.filter (fun v => v.length ≤ l)))
    (fun K => (indepSets (treeG α) (S.filter (fun v => ¬ v.length ≤ l))).filter
      (fun J => ∀ t ∈ J, t.length = l + 1 → t.dropLast ∉ K)) (fun p => F (p.1 ∪ p.2))]
  refine Finset.sum_nbij' (fun I => (⟨I.filter (fun v => v.length ≤ l),
      I.filter (fun v => ¬ v.length ≤ l)⟩ : (_ : Finset (List α)) × Finset (List α)))
    (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · -- the split of an independent set is a compatible pair
    intro I hI
    obtain ⟨hIS, hII⟩ := (mem_indepSets_iff (treeG α)).1 hI
    rw [Finset.mem_sigma, mem_filter]
    refine ⟨(mem_indepSets_iff (treeG α)).2 ⟨filter_subset_filter _ hIS,
      fun x hx y hy => hII x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩,
      (mem_indepSets_iff (treeG α)).2 ⟨filter_subset_filter _ hIS,
      fun x hx y hy => hII x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩, ?_⟩
    intro t ht htl hpar
    have hne : t ≠ [] := by
      rintro rfl
      simp at htl
    exact hII _ (mem_filter.1 hpar).1 t (mem_filter.1 ht).1 (h9_adj_parent hne)
  · -- the union of a compatible pair is independent
    rintro ⟨K, J⟩ hp
    rw [Finset.mem_sigma, mem_filter] at hp
    obtain ⟨hK, hJ, hc⟩ := hp
    obtain ⟨hKS, hKI⟩ := (mem_indepSets_iff (treeG α)).1 hK
    obtain ⟨hJS, hJI⟩ := (mem_indepSets_iff (treeG α)).1 hJ
    have hcross : ∀ x ∈ K, ∀ y ∈ J, ¬ (treeG α).Adj x y := by
      intro x hx y hy hxy
      obtain ⟨hyl, hyx⟩ := h9_cross (mem_filter.1 (hKS hx)).2 (mem_filter.1 (hJS hy)).2 hxy
      exact hc y hy hyl (by rw [hyx]; exact hx)
    refine (mem_indepSets_iff (treeG α)).2 ⟨union_subset (hKS.trans (filter_subset _ _))
      (hJS.trans (filter_subset _ _)), ?_⟩
    intro x hx y hy hxy
    rcases mem_union.1 hx with hxK | hxJ <;> rcases mem_union.1 hy with hyK | hyJ
    · exact hKI x hxK y hyK hxy
    · exact hcross x hxK y hyJ hxy
    · exact hcross y hyK x hxJ hxy.symm
    · exact hJI x hxJ y hyJ hxy
  · -- left inverse
    intro I _
    exact filter_union_filter_not_eq _ I
  · -- right inverse
    rintro ⟨K, J⟩ hp
    rw [Finset.mem_sigma, mem_filter] at hp
    obtain ⟨hK, hJ, -⟩ := hp
    have hKl : ∀ x ∈ K, x.length ≤ l := fun x hx =>
      (mem_filter.1 (((mem_indepSets_iff (treeG α)).1 hK).1 hx)).2
    have hJl : ∀ x ∈ J, ¬ x.length ≤ l := fun x hx =>
      (mem_filter.1 (((mem_indepSets_iff (treeG α)).1 hJ).1 hx)).2
    show (⟨(K ∪ J).filter (fun v => v.length ≤ l), (K ∪ J).filter (fun v => ¬ v.length ≤ l)⟩ :
      (_ : Finset (List α)) × Finset (List α)) = ⟨K, J⟩
    rw [filter_union, filter_union, filter_true_of_mem hKl, filter_false_of_mem hJl,
      filter_false_of_mem (fun x hx h => h (hKl x hx)), filter_true_of_mem hJl, union_empty,
      empty_union]
  · -- the summands agree
    intro I _
    show F I = F (I.filter (fun v => v.length ≤ l) ∪ I.filter (fun v => ¬ v.length ≤ l))
    rw [filter_union_filter_not_eq]

/-- The numerator of `condLev` (`B_l = β`) as a sum over independent sets. -/
private def h9_num (X : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (f : Finset (List α) → ℝ)
    (β : Finset (List α)) : ℝ :=
  ∑ I ∈ indepSets (treeG α) X, if lev l I = β then (∏ x ∈ I, lam x) * f I else 0

private lemma h9_condLev_eq (X : Finset (List α)) (lam : List α → ℝ) (l : ℕ)
    (f : Finset (List α) → ℝ) (β : Finset (List α)) :
    condLev X lam l f β = h9_num X lam l f β / h9_num X lam l (fun _ => 1) β := by
  have h1 : ∑ I : Cfg X, (if lev l I.1 = β then wt X lam I * f I.1 else 0) =
      h9_num X lam l f β :=
    Finset.sum_coe_sort (indepSets (treeG α) X)
      (fun I => if lev l I = β then (∏ x ∈ I, lam x) * f I else 0)
  have h2 : ∑ I : Cfg X, (if lev l I.1 = β then wt X lam I else 0) =
      h9_num X lam l (fun _ => 1) β := by
    unfold h9_num
    simp only [mul_one]
    exact Finset.sum_coe_sort (indepSets (treeG α) X)
      (fun I => if lev l I = β then (∏ x ∈ I, lam x) else 0)
  unfold condLev
  rw [h1, h2]

/-- The actual level data of an independent set has positive conditioning mass. -/
private lemma h9_num_pos {X : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ X, 0 < lam v)
    (l : ℕ) {J : Finset (List α)} (hJ : J ∈ indepSets (treeG α) X) :
    0 < h9_num X lam l (fun _ => 1) (lev l J) := by
  unfold h9_num
  refine sum_pos' (fun I hI => ?_) ⟨J, hJ, ?_⟩
  · split_ifs
    · rw [mul_one]
      exact prod_nonneg fun x hx => (hlam x (((mem_indepSets_iff (treeG α)).1 hI).1 hx)).le
    · exact le_rfl
  · rw [if_pos rfl, mul_one]
    exact prod_pos fun x hx => hlam x (((mem_indepSets_iff (treeG α)).1 hJ).1 hx)

/-- `condLev` is affine in the test. -/
private lemma h9_condLev_affine {X : Finset (List α)} {lam : List α → ℝ} {l : ℕ}
    {β : Finset (List α)} (hD : h9_num X lam l (fun _ => 1) β ≠ 0) (c₀ c₁ c₂ : ℝ)
    (f f₁ f₂ : Finset (List α) → ℝ) (hf : ∀ J, f J = c₀ + c₁ * f₁ J + c₂ * f₂ J) :
    condLev X lam l f β = c₀ + c₁ * condLev X lam l f₁ β + c₂ * condLev X lam l f₂ β := by
  simp only [h9_condLev_eq X lam l _ β]
  have key : h9_num X lam l f β = c₀ * h9_num X lam l (fun _ => 1) β +
      c₁ * h9_num X lam l f₁ β + c₂ * h9_num X lam l f₂ β := by
    unfold h9_num
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun I _ => ?_
    split_ifs
    · rw [hf]; ring
    · ring
  rw [key]
  field_simp

/-- A test determined by the level data has conditional expectation its value there. -/
private lemma h9_condLev_lev {X : Finset (List α)} {lam : List α → ℝ} {l : ℕ}
    {β : Finset (List α)} (hD : h9_num X lam l (fun _ => 1) β ≠ 0)
    (f φ : Finset (List α) → ℝ) (hf : ∀ J, f J = φ (lev l J)) :
    condLev X lam l f β = φ β := by
  rw [h9_condLev_eq]
  have key : h9_num X lam l f β = φ β * h9_num X lam l (fun _ => 1) β := by
    unfold h9_num
    rw [mul_sum]
    refine sum_congr rfl fun I _ => ?_
    split_ifs with h
    · rw [hf, h]; ring
    · ring
  rw [key, mul_div_cancel_right₀ _ hD]

/-- **Markov property at level `l`** (numerator form): for a test of the sites of depth `≤ l`, the
`B_l = β` numerator factorizes through the depth-`≤ l` part, with a factor depending on `β` only. -/
private lemma h9_num_low (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α))
    (f : Finset (List α) → ℝ)
    (hf : ∀ K J : Finset (List α), (∀ x ∈ J, ¬ x.length ≤ l) → f (K ∪ J) = f K) :
    h9_num S lam l f β = h9_num (S.filter (fun v => v.length ≤ l)) lam l f β *
      ∑ J ∈ (indepSets (treeG α) (S.filter (fun v => ¬ v.length ≤ l))).filter
        (fun J => ∀ t ∈ J, t.length = l + 1 → t.dropLast ∉ β), ∏ x ∈ J, lam x := by
  unfold h9_num
  rw [h9_split S l, sum_mul]
  refine sum_congr rfl fun K hK => ?_
  have hKl : ∀ x ∈ K, x.length ≤ l := fun x hx =>
    (mem_filter.1 (((mem_indepSets_iff (treeG α)).1 hK).1 hx)).2
  have hJl : ∀ J ∈ indepSets (treeG α) (S.filter (fun v => ¬ v.length ≤ l)),
      ∀ x ∈ J, ¬ x.length ≤ l := fun J hJ x hx =>
    (mem_filter.1 (((mem_indepSets_iff (treeG α)).1 hJ).1 hx)).2
  have hlev : ∀ J : Finset (List α), (∀ x ∈ J, ¬ x.length ≤ l) → lev l (K ∪ J) = lev l K := by
    intro J hJ
    unfold lev
    rw [filter_union, filter_false_of_mem (fun x hx h => hJ x hx (le_of_eq h)), union_empty]
  have hdisj : ∀ J : Finset (List α), (∀ x ∈ J, ¬ x.length ≤ l) → Disjoint K J := by
    intro J hJ
    rw [disjoint_left]
    intro x hxK hxJ
    exact hJ x hxJ (hKl x hxK)
  by_cases hKβ : lev l K = β
  · rw [if_pos hKβ]
    have hfilt : (indepSets (treeG α) (S.filter (fun v => ¬ v.length ≤ l))).filter
          (fun J => ∀ t ∈ J, t.length = l + 1 → t.dropLast ∉ K) =
        (indepSets (treeG α) (S.filter (fun v => ¬ v.length ≤ l))).filter
          (fun J => ∀ t ∈ J, t.length = l + 1 → t.dropLast ∉ β) := by
      refine filter_congr fun J _ => ?_
      refine forall₂_congr fun t _ => imp_congr_right fun ht => ?_
      have hl : t.dropLast.length = l := by rw [List.length_dropLast, ht]; omega
      rw [← hKβ]
      unfold lev
      rw [mem_filter]
      simp only [hl, and_true]
    rw [hfilt, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    have hJ' := hJl J (mem_filter.1 hJ).1
    rw [hlev J hJ', if_pos hKβ, prod_union (hdisj J hJ'), hf K J hJ']
    ring
  · rw [if_neg hKβ, zero_mul]
    refine sum_eq_zero fun J hJ => ?_
    rw [hlev J (hJl J (mem_filter.1 hJ).1), if_neg hKβ]

/-- On the depth-`≤ l` part, the configurations with `B_l = β` are those of the truncated tree. -/
private lemma h9_num_AT (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ)
    {β β' : Finset (List α)} (hβT : ∀ x ∈ β, ∀ s ∈ β', s.dropLast ≠ x)
    (hβ'l : ∀ s ∈ β', s.length = l + 1) (f : Finset (List α) → ℝ) :
    h9_num (S.filter (fun v => v.length ≤ l)) lam l f β = h9_num (trunc1 S l β') lam l f β := by
  unfold h9_num
  symm
  refine sum_subset (fun K hK => ?_) (fun K hKA hKT => ?_)
  · obtain ⟨hKT, hKI⟩ := (mem_indepSets_iff (treeG α)).1 hK
    exact (mem_indepSets_iff (treeG α)).2 ⟨hKT.trans (filter_subset _ _), hKI⟩
  · rw [if_neg]
    intro hKβ
    apply hKT
    obtain ⟨hKA', hKI⟩ := (mem_indepSets_iff (treeG α)).1 hKA
    refine (mem_indepSets_iff (treeG α)).2 ⟨fun x hx => mem_filter.2 ⟨hKA' hx, fun s hs hsx => ?_⟩,
      hKI⟩
    have hxl : x.length ≤ l := (mem_filter.1 (hKA' hx)).2
    have hsl : s.dropLast.length = l := by rw [List.length_dropLast, hβ'l s hs]; omega
    rcases eq_or_lt_of_le hxl with h | h
    · have hxβ : x ∈ lev l K := mem_filter.2 ⟨hx, h⟩
      rw [hKβ] at hxβ
      exact hβT x hxβ s hs hsx
    · rw [hsx] at hsl
      omega

/-- **Markov property at level `l + 1`** (numerator form): for a test of the sites of depth `≤ l`,
the `B_{l+1} = β'` numerator is the truncated-tree partition sum times a factor depending on `β'`
only. -/
private lemma h9_num_high (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ)
    (β' : Finset (List α)) (f : Finset (List α) → ℝ)
    (hf : ∀ K J : Finset (List α), (∀ x ∈ J, ¬ x.length ≤ l) → f (K ∪ J) = f K) :
    h9_num S lam (l + 1) f β' =
      (∑ K ∈ indepSets (treeG α) (trunc1 S l β'), (∏ x ∈ K, lam x) * f K) *
        ∑ J ∈ indepSets (treeG α) (S.filter (fun v => ¬ v.length ≤ l)),
          if lev (l + 1) J = β' then ∏ x ∈ J, lam x else 0 := by
  have hTA : indepSets (treeG α) (trunc1 S l β') ⊆
      indepSets (treeG α) (S.filter (fun v => v.length ≤ l)) := fun K hK => by
    obtain ⟨hKT, hKI⟩ := (mem_indepSets_iff (treeG α)).1 hK
    exact (mem_indepSets_iff (treeG α)).2 ⟨hKT.trans (filter_subset _ _), hKI⟩
  have hmemT : ∀ K ∈ indepSets (treeG α) (S.filter (fun v => v.length ≤ l)),
      (K ∈ indepSets (treeG α) (trunc1 S l β') ↔ ∀ t ∈ β', t.dropLast ∉ K) := by
    intro K hK
    obtain ⟨hKA, hKI⟩ := (mem_indepSets_iff (treeG α)).1 hK
    rw [mem_indepSets_iff]
    constructor
    · rintro ⟨hKT, -⟩ t ht htK
      exact (mem_filter.1 (hKT htK)).2 t ht rfl
    · intro h
      refine ⟨fun x hx => mem_filter.2 ⟨hKA hx, fun t ht htx => h t ht ?_⟩, hKI⟩
      rw [htx]; exact hx
  have hKl : ∀ K ∈ indepSets (treeG α) (S.filter (fun v => v.length ≤ l)),
      ∀ x ∈ K, x.length ≤ l := fun K hK x hx =>
    (mem_filter.1 (((mem_indepSets_iff (treeG α)).1 hK).1 hx)).2
  have hJl : ∀ J ∈ indepSets (treeG α) (S.filter (fun v => ¬ v.length ≤ l)),
      ∀ x ∈ J, ¬ x.length ≤ l := fun J hJ x hx =>
    (mem_filter.1 (((mem_indepSets_iff (treeG α)).1 hJ).1 hx)).2
  have hlev : ∀ K J : Finset (List α), (∀ x ∈ K, x.length ≤ l) →
      lev (l + 1) (K ∪ J) = lev (l + 1) J := by
    intro K J hK
    unfold lev
    rw [filter_union, filter_false_of_mem (fun x hx h => by have := hK x hx; omega), empty_union]
  unfold h9_num
  rw [h9_split S l]
  refine (sum_subset hTA ?_).symm.trans ?_
  · intro K hKA hKT
    refine sum_eq_zero fun J hJ => ?_
    obtain ⟨-, hc⟩ := mem_filter.1 hJ
    rw [hlev K J (hKl K hKA), if_neg]
    intro hJβ
    apply hKT
    rw [hmemT K hKA]
    intro t ht htK
    rw [← hJβ] at ht
    obtain ⟨htJ, htl⟩ := mem_filter.1 ht
    exact hc t htJ htl htK
  · rw [sum_mul]
    refine sum_congr rfl fun K hKT => ?_
    have hKA := hTA hKT
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun J hJ => ?_
    by_cases hJβ : lev (l + 1) J = β'
    · have hc : ∀ t ∈ J, t.length = l + 1 → t.dropLast ∉ K := by
        intro t htJ htl htK
        have ht : t ∈ lev (l + 1) J := mem_filter.2 ⟨htJ, htl⟩
        rw [hJβ] at ht
        exact (hmemT K hKA).1 hKT t ht htK
      have hdisj : Disjoint K J := by
        rw [disjoint_left]
        intro x hxK hxJ
        exact hJl J hJ x hxJ (hKl K hKA x hxK)
      rw [if_pos hc, hlev K J (hKl K hKA), if_pos hJβ, if_pos hJβ, prod_union hdisj,
        hf K J (hJl J hJ)]
      ring
    · rw [if_neg hJβ, mul_zero]
      by_cases hc : ∀ t ∈ J, t.length = l + 1 → t.dropLast ∉ K
      · rw [if_pos hc, hlev K J (hKl K hKA), if_neg hJβ]
      · rw [if_neg hc]

/-- **Markov property at level `l`**: `E_S[g | B_l = β] = E_T[g | B_l = β]`. -/
private lemma h9_low {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ} {β β' : Finset (List α)}
    (hpos : 0 < h9_num S lam l (fun _ => 1) β) (hβT : ∀ x ∈ β, ∀ s ∈ β', s.dropLast ≠ x)
    (hβ'l : ∀ s ∈ β', s.length = l + 1) (g : Finset (List α) → ℝ)
    (hg : ∀ K J : Finset (List α), (∀ x ∈ J, ¬ x.length ≤ l) → g (K ∪ J) = g K) :
    condLev S lam l g β = condLev (trunc1 S l β') lam l g β := by
  rw [h9_num_low S lam l β (fun _ => 1) (fun _ _ _ => rfl)] at hpos
  rw [h9_condLev_eq S, h9_condLev_eq (trunc1 S l β'), h9_num_low S lam l β g hg,
    h9_num_low S lam l β (fun _ => 1) (fun _ _ _ => rfl),
    mul_div_mul_right _ _ (right_ne_zero_of_mul hpos.ne'), h9_num_AT S lam l hβT hβ'l,
    h9_num_AT S lam l hβT hβ'l]

/-- **Markov property at level `l + 1`**: `E_S[g | B_{l+1} = β'] = E_T[g]`. -/
private lemma h9_high {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ} {β' : Finset (List α)}
    (hpos : 0 < h9_num S lam (l + 1) (fun _ => 1) β') (g : Finset (List α) → ℝ)
    (hg : ∀ K J : Finset (List α), (∀ x ∈ J, ¬ x.length ≤ l) → g (K ∪ J) = g K) :
    condLev S lam (l + 1) g β' = hcE (trunc1 S l β') lam g := by
  rw [h9_num_high S lam l β' (fun _ => 1) (fun _ _ _ => rfl)] at hpos
  rw [h9_condLev_eq, h9_num_high S lam l β' g hg,
    h9_num_high S lam l β' (fun _ => 1) (fun _ _ _ => rfl),
    mul_div_mul_right _ _ (right_ne_zero_of_mul hpos.ne')]
  unfold hcE hcZ
  simp only [mul_one]
  congr 1
  · exact (Finset.sum_coe_sort (indepSets (treeG α) (trunc1 S l β'))
      (fun K => (∏ x ∈ K, lam x) * g K)).symm
  · exact (Finset.sum_coe_sort (indepSets (treeG α) (trunc1 S l β'))
      (fun K => ∏ x ∈ K, lam x)).symm

/-- A deleted site has message `0`. -/
private lemma h9_occMsg_of_not_mem {T : Finset (List α)} {lam : List α → ℝ} {s : List α}
    (hs : s ∉ T) : occMsg T lam s = 0 := by
  unfold occMsg marg hcE
  rw [sum_eq_zero fun J _ => ?_, zero_div]
  have hJ : s ∉ J.1 := fun h =>
    hs (mem_filter.1 ((((mem_indepSets_iff (treeG α)).1 J.2).1) h)).1
  simp [ind, hJ]

/-- A free leaf at maximal depth has message `λ_s/(1+λ_s)` ("Its active level-`l` sites have
parameters `p_s=λ_s/(1+λ_s)` at a vacant parent"). -/
private lemma h9_occMsg_leaf {T : Finset (List α)} {lam : List α → ℝ} {s : List α} (hs : s ∈ T)
    (hT : ∀ v ∈ T, v.length ≤ s.length) : occMsg T lam s = lam s / (1 + lam s) := by
  have hsub : subtree T s = {s} := by
    ext v
    simp only [subtree, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hv, hsv⟩
      exact (hsv.eq_of_length (le_antisymm hsv.length_le (hT v hv))).symm
    · rintro rfl
      exact ⟨hs, List.prefix_refl _⟩
  have hind : indepSets (treeG α) ({s} : Finset (List α)) = {∅, {s}} := by
    ext J
    rw [mem_indepSets_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hJ, -⟩
      exact subset_singleton_iff.1 hJ
    · rintro (rfl | rfl)
      · exact ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
      · refine ⟨subset_refl _, fun x hx y hy => ?_⟩
        rw [mem_singleton] at hx hy
        subst hx; subst hy
        exact (treeG α).irrefl
  have h1 : ∑ I : Cfg ({s} : Finset (List α)), wt {s} lam I * ind s I.1 =
      ∑ J ∈ indepSets (treeG α) ({s} : Finset (List α)), (∏ x ∈ J, lam x) * ind s J :=
    Finset.sum_coe_sort _ (fun J => (∏ x ∈ J, lam x) * ind s J)
  have h2 : ∑ I : Cfg ({s} : Finset (List α)), wt {s} lam I =
      ∑ J ∈ indepSets (treeG α) ({s} : Finset (List α)), ∏ x ∈ J, lam x :=
    Finset.sum_coe_sort _ (fun J => ∏ x ∈ J, lam x)
  have hne : (∅ : Finset (List α)) ≠ {s} := fun h => singleton_ne_empty s h.symm
  unfold occMsg marg hcE hcZ
  rw [hsub, h1, h2, hind, sum_pair hne, sum_pair hne]
  simp [ind]

/-- At a site with no occupied child, `D_s = σ_s − λ_s/(1+λ_s)·(1 − σ_{par(s)})`. -/
private lemma h9_hD_free (lam : List α → ℝ) {s : List α} {J : Finset (List α)}
    (hch : ∀ i : α, s ++ [i] ∉ J) :
    hD lam s J = ind s J - lam s / (1 + lam s) * (1 - parInd s J) := by
  have key : (∀ w ∈ J, ¬ (treeG α).Adj s w) ↔ ¬ (s ≠ [] ∧ s.dropLast ∈ J) := by
    constructor
    · rintro h ⟨hne, hpar⟩
      exact h _ hpar (h9_adj_parent hne).symm
    · intro h w hw hsw
      have hsw' : (∃ i, w = s ++ [i]) ∨ (∃ i, s = w ++ [i]) := hsw
      rcases hsw' with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hch i hw
      · exact h ⟨by simp, by simpa using hw⟩
  unfold hD hcD ind parInd
  by_cases h : ∀ w ∈ J, ¬ (treeG α).Adj s w
  · rw [if_pos h, if_neg (key.1 h)]; ring
  · rw [if_neg h, if_pos (not_not.1 (mt key.2 h))]; ring

/-- At a site with an occupied child, `D_s = 0` ("Level-`l` vacancies forced by the pins give zero
terms"). -/
private lemma h9_hD_blocked (lam : List α → ℝ) {s t : List α} {J : Finset (List α)}
    (hJ : IsIndep (treeG α) J) (ht : t ∈ J) (hne : t ≠ []) (hts : t.dropLast = s) :
    hD lam s J = 0 := by
  have hadj : (treeG α).Adj s t := hts ▸ h9_adj_parent hne
  have hsJ : s ∉ J := fun hs => hJ s hs t ht hadj
  have hnb : ¬ ∀ w ∈ J, ¬ (treeG α).Adj s w := fun h => h t ht hadj
  unfold hD hcD
  rw [if_neg hsJ, if_neg hnb]; ring

end Helpers

/-- **(H9)** (node `h9`; verbatim restatement of the frozen statement). heat.md (H9): "Now set
`M_l=E[σ_o|B_l]` … Conditional on `B_{l+1}`, use (H2) for the truncated tree to level `l` with the
lower pins fixed. Its active level-`l` sites have parameters `p_s=λ_s/(1+λ_s)` at a vacant parent.
Level-`l` vacancies forced by the pins give zero terms. By the Markov property,
`M_l−M_{l+1}=Σ_{|s|=l}a_sD_s−Σ_{|s|=l}a_sp_s(σ_{par(s)}−E[σ_{par(s)}|B_l])`. … The coefficients
`a_s` use just `B_l,B_{l+1}`, omitting `σ_s`." Stated for **any** coefficient family `a β'`
satisfying the (H2) identity on the truncated pinned trees `trunc1 S l β'`. -/
theorem h9 {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 < lam v) (l : ℕ)
    (a : Finset (List α) → List α → Finset (List α) → ℝ)
    (ha : ∀ β' ⊆ level S (l + 1), ∀ β ⊆ level (trunc1 S l β') l,
      condLev (trunc1 S l β') lam l (fun J => ind [] J - occMsg (trunc1 S l β') lam []) β =
        ∑ s ∈ level (trunc1 S l β') l,
          a β' s (β.erase s) * condLev (trunc1 S l β') lam l (Ysh (trunc1 S l β') lam s) β)
    (I : Cfg S) :
    condLev S lam l (ind []) (lev l I.1) - condLev S lam (l + 1) (ind []) (lev (l + 1) I.1) =
      ∑ s ∈ level S l, a (lev (l + 1) I.1) s ((lev l I.1).erase s) * hD lam s I.1 -
      ∑ s ∈ level S l, a (lev (l + 1) I.1) s ((lev l I.1).erase s) *
        occMsg (trunc1 S l (lev (l + 1) I.1)) lam s *
          (parInd s I.1 - condLev S lam l (parInd s) (lev l I.1)) := by
  obtain ⟨hIS, hII⟩ := (mem_indepSets_iff (treeG α)).1 I.2
  have hposl : 0 < h9_num S lam l (fun _ => 1) (lev l I.1) := h9_num_pos hlam l I.2
  have hposl1 : 0 < h9_num S lam (l + 1) (fun _ => 1) (lev (l + 1) I.1) :=
    h9_num_pos hlam (l + 1) I.2
  generalize hβ : lev l I.1 = β at hposl ⊢
  generalize hβ' : lev (l + 1) I.1 = β' at hposl1 ⊢
  -- the level data
  have hmemβ : ∀ x, x ∈ β ↔ x ∈ I.1 ∧ x.length = l := fun x => by rw [← hβ]; exact mem_filter
  have hmemβ' : ∀ x, x ∈ β' ↔ x ∈ I.1 ∧ x.length = l + 1 := fun x => by
    rw [← hβ']; exact mem_filter
  have hβ'l : ∀ t ∈ β', t.length = l + 1 := fun t ht => ((hmemβ' t).1 ht).2
  have hβ'ne : ∀ t ∈ β', t ≠ [] := fun t ht h => by
    have := hβ'l t ht
    rw [h] at this
    simp at this
  -- no occupied level-`l` site is the parent of an occupied level-`(l+1)` site
  have hβT0 : ∀ x ∈ β, ∀ t ∈ β', t.dropLast ≠ x := by
    intro x hx t ht htx
    have hadj : (treeG α).Adj x t := htx ▸ h9_adj_parent (hβ'ne t ht)
    exact hII x ((hmemβ x).1 hx).1 t ((hmemβ' t).1 ht).1 hadj
  -- the truncated tree
  have hmemT : ∀ v, v ∈ trunc1 S l β' ↔ (v ∈ S ∧ v.length ≤ l) ∧ ∀ t ∈ β', t.dropLast ≠ v :=
    fun v => by unfold trunc1; rw [mem_filter, mem_filter]
  have hTS : ∀ v ∈ trunc1 S l β', v ∈ S := fun v hv => ((hmemT v).1 hv).1.1
  have hTl : ∀ v ∈ trunc1 S l β', v.length ≤ l := fun v hv => ((hmemT v).1 hv).1.2
  have hβsubT : β ⊆ level (trunc1 S l β') l := by
    intro x hx
    obtain ⟨hxI, hxl⟩ := (hmemβ x).1 hx
    exact mem_filter.2 ⟨(hmemT x).2 ⟨⟨hIS hxI, le_of_eq hxl⟩, hβT0 x hx⟩, hxl⟩
  have hβ'S : β' ⊆ level S (l + 1) := fun t ht =>
    mem_filter.2 ⟨hIS ((hmemβ' t).1 ht).1, ((hmemβ' t).1 ht).2⟩
  -- the conditioning mass of `β` in the truncated tree
  have hβind : β ∈ indepSets (treeG α) (trunc1 S l β') := by
    refine (mem_indepSets_iff (treeG α)).2 ⟨fun x hx => (mem_filter.1 (hβsubT hx)).1, ?_⟩
    intro x hx y hy
    exact hII x ((hmemβ x).1 hx).1 y ((hmemβ y).1 hy).1
  have hlevβ : lev l β = β := filter_true_of_mem fun x hx => ((hmemβ x).1 hx).2
  have hDT : h9_num (trunc1 S l β') lam l (fun _ => 1) β ≠ 0 := by
    have := h9_num_pos (fun v hv => hlam v (hTS v hv)) l hβind
    rw [hlevβ] at this
    exact this.ne'
  -- `M_l` and `M_{l+1}` (Markov property)
  have hg0 : ∀ K J : Finset (List α), (∀ x ∈ J, ¬ x.length ≤ l) → ind [] (K ∪ J) = ind [] K := by
    intro K J hJ
    have : ([] : List α) ∉ J := fun h => hJ [] h (Nat.zero_le l)
    unfold ind
    simp only [mem_union, this, or_false]
  have hMl : condLev S lam l (ind []) β = condLev (trunc1 S l β') lam l (ind []) β :=
    h9_low hposl hβT0 hβ'l (ind []) hg0
  have hMl1 : condLev S lam (l + 1) (ind []) β' = occMsg (trunc1 S l β') lam [] := by
    rw [h9_high hposl1 (ind []) hg0, occMsg_nil]
    rfl
  have hpar : ∀ s ∈ level S l,
      condLev S lam l (parInd s) β = condLev (trunc1 S l β') lam l (parInd s) β := by
    intro s hs
    refine h9_low hposl hβT0 hβ'l (parInd s) fun K J hJ => ?_
    have hsl : s.length = l := (mem_filter.1 hs).2
    have : s.dropLast ∉ J := fun h => hJ _ h (by rw [List.length_dropLast, hsl]; omega)
    unfold parInd
    simp only [mem_union, this, or_false]
  -- linear algebra of `condLev` on the truncated tree
  have hlin : condLev (trunc1 S l β') lam l (fun J => ind [] J - occMsg (trunc1 S l β') lam []) β =
      condLev (trunc1 S l β') lam l (ind []) β - occMsg (trunc1 S l β') lam [] := by
    rw [h9_condLev_affine hDT (-occMsg (trunc1 S l β') lam []) 1 0
      (fun J => ind [] J - occMsg (trunc1 S l β') lam []) (ind []) (ind [])
      (fun J => by ring)]
    ring
  have hY : ∀ s ∈ level (trunc1 S l β') l,
      condLev (trunc1 S l β') lam l (Ysh (trunc1 S l β') lam s) β =
        ind s β - occMsg (trunc1 S l β') lam s *
          (1 - condLev (trunc1 S l β') lam l (parInd s) β) := by
    intro s hs
    have hsl : s.length = l := (mem_filter.1 hs).2
    have hind : condLev (trunc1 S l β') lam l (ind s) β = ind s β :=
      h9_condLev_lev hDT (ind s) (ind s) fun J => by
        unfold ind lev
        simp [mem_filter, hsl]
    rw [h9_condLev_affine hDT (-occMsg (trunc1 S l β') lam s) 1 (occMsg (trunc1 S l β') lam s)
      (Ysh (trunc1 S l β') lam s) (ind s) (parInd s) (fun J => by unfold Ysh; ring), hind]
    ring
  -- the per-site identity
  have hlevTS : level (trunc1 S l β') l ⊆ level S l := fun s hs =>
    mem_filter.2 ⟨hTS s (mem_filter.1 hs).1, (mem_filter.1 hs).2⟩
  have hterm : ∀ s ∈ level S l,
      a β' s (β.erase s) * hD lam s I.1 - a β' s (β.erase s) * occMsg (trunc1 S l β') lam s *
          (parInd s I.1 - condLev S lam l (parInd s) β) =
        if s ∈ level (trunc1 S l β') l then
          a β' s (β.erase s) * condLev (trunc1 S l β') lam l (Ysh (trunc1 S l β') lam s) β
        else 0 := by
    intro s hs
    obtain ⟨hsS, hsl⟩ := mem_filter.1 hs
    split_ifs with hsT
    · -- an active leaf of the truncated tree
      have hsT' : s ∈ trunc1 S l β' := (mem_filter.1 hsT).1
      have hocc : occMsg (trunc1 S l β') lam s = lam s / (1 + lam s) :=
        h9_occMsg_leaf hsT' (fun v hv => by rw [hsl]; exact hTl v hv)
      have hch : ∀ i : α, s ++ [i] ∉ I.1 := by
        intro i hi
        have hβ'i : s ++ [i] ∈ β' := (hmemβ' _).2 ⟨hi, by simp [hsl]⟩
        exact ((hmemT s).1 hsT').2 _ hβ'i (by simp)
      have hindβ : ind s I.1 = ind s β := by
        unfold ind
        simp [hmemβ, hsl]
      rw [hY s hsT, h9_hD_free lam hch, hpar s hs, hocc, hindβ]
      ring
    · -- a level-`l` vacancy forced by an occupied child
      have hsT' : s ∉ trunc1 S l β' := fun h => hsT (mem_filter.2 ⟨h, hsl⟩)
      obtain ⟨t, ht, hts⟩ : ∃ t ∈ β', t.dropLast = s := by
        by_contra hne
        exact hsT' ((hmemT s).2 ⟨⟨hsS, le_of_eq hsl⟩, fun t ht hts => hne ⟨t, ht, hts⟩⟩)
      rw [h9_hD_blocked lam hII ((hmemβ' t).1 ht).1 (hβ'ne t ht) hts, h9_occMsg_of_not_mem hsT']
      ring
  -- assemble
  rw [hMl, hMl1, ← hlin, ha β' hβ'S β hβsubT, ← sum_sub_distrib, sum_congr rfl hterm, sum_ite_mem,
    inter_eq_right.2 hlevTS]

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **(H9)** (node `h9`), under the name requested by the round-1 workflow: verbatim the frozen
statement of `CritFPTAS.SCHeat.h9` (`SCHeatNodes.lean`), proved without hypotheses (neither
`may_assume` entry is needed); proof `CritFPTAS.SCHeat.N.h9`. heat.md (H9): "By the Markov
property, `M_l−M_{l+1}=Σ_{|s|=l}a_sD_s−Σ_{|s|=l}a_sp_s(σ_{par(s)}−E[σ_{par(s)}|B_l])`." -/
theorem h9_proof {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 < lam v) (l : ℕ)
    (a : Finset (List α) → List α → Finset (List α) → ℝ)
    (ha : ∀ β' ⊆ level S (l + 1), ∀ β ⊆ level (trunc1 S l β') l,
      condLev (trunc1 S l β') lam l (fun J => ind [] J - occMsg (trunc1 S l β') lam []) β =
        ∑ s ∈ level (trunc1 S l β') l,
          a β' s (β.erase s) * condLev (trunc1 S l β') lam l (Ysh (trunc1 S l β') lam s) β)
    (I : Cfg S) :
    condLev S lam l (ind []) (lev l I.1) - condLev S lam (l + 1) (ind []) (lev (l + 1) I.1) =
      ∑ s ∈ level S l, a (lev (l + 1) I.1) s ((lev l I.1).erase s) * hD lam s I.1 -
      ∑ s ∈ level S l, a (lev (l + 1) I.1) s ((lev l I.1).erase s) *
        occMsg (trunc1 S l (lev (l + 1) I.1)) lam s *
          (parInd s I.1 - condLev S lam l (parInd s) (lev l I.1)) :=
  N.h9 S lam hlam l a ha I

end CritFPTAS.SCHeat

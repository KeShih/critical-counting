import CritFPTAS.SCHeatDefs
import CritFPTAS.SCClockHC

/-!
# SC-HEAT node `tree_rec` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §11.3 (row `tree_rec`).
This file proves the frozen statement `CritFPTAS.SCHeat.tree_rec` of `SCHeatNodes.lean:86`
(restated verbatim below as the conclusion of `CritFPTAS.SCHeat.tree_rec_proof`, alias
`CritFPTAS.SCHeat.N.tree_rec`) from its single `may_assume` entry `cfg_split`, taken as the
explicit hypothesis `H_cfg_split` (verbatim the frozen statement of `cfg_split`, at universe `u`).
It does **not** import `SCHeatNodes`.

Proof (heat.md §1: "This follows by splitting according to the spin at `v`"). Write
`T = subtree S v` and `Z(X) = Σ_{I ∈ Cfg X} wt I` (`hcZ`, `= SCClock.Zw`).
* `v ∉ S`: `v ∉ T`, so `σ_v ≡ 0` on `Cfg T` and the message is `0` (`SCClock.hcOcc_of_notMem`).
* `v ∈ S`: splitting on `σ_v` (`SCClock.sum_occ_mul_eq`, `SCClock.Zw_delete`) gives
  `p_v = λ_v Z(T − N[v]) / (Z(T − v) + λ_v Z(T − N[v]))`.
  `T − v` is the union of the child subtrees `subtree S (v ++ [i])` (`tree_rec_U`) and `T − N[v]`
  the union of the same subtrees with their roots deleted (`tree_rec_W`). These pieces are
  pairwise non-adjacent and `v` (the parent of every child) is absent, so `cfg_split` at the child
  `v ++ [j]` (with `F = 1`) peels off one factor: `Z(X) = Z(X ∖ sub_X c) · Z(sub_X c)`
  (`tree_rec_split`). Induction over the finset of children (`tree_rec_prodU`, `tree_rec_prodW`)
  gives `Z(T − v) = ∏ᵢ Z(sub c_i)` and `Z(T − N[v]) = ∏ᵢ Z(sub c_i − c_i)`.
* `1 − p_c = Z(sub c − c)/Z(sub c)` for every slot `c` (`tree_rec_one_sub`; for a non-free slot
  both sides are `1`). Hence `∏ᵢ(1 − p_{v i}) = Z(T − N[v])/Z(T − v)` and the `SCRP.parOcc` algebra
  closes the case. All partition functions are `≥ 1` (the empty configuration has weight `1`,
  activities nonnegative on `S`).

Reused (exact names): `SCClock.Zw`, `SCClock.hcOcc`, `SCClock.hcE`, `SCClock.Zw_delete`,
`SCClock.sum_occ_mul_eq`, `SCClock.hcOcc_of_notMem`, `SCClock.mem_indepSets`,
`SCClock.empty_mem_indepSets` (root module `SCClockHC`); `CritFPTAS.delN`, `CritFPTAS.indepSets`;
the definitions `Cfg`, `wt`, `hcZ`, `hcE`, `marg`, `ind`, `subtree`, `occMsg`, `treeG`, `treeAdj` of
`SCHeatDefs` and `SCRP.parOcc`; Mathlib `Finset.sum_coe_sort`, `Finset.single_le_sum`,
`Finset.prod_div_distrib`, `Finset.induction_on`, `Finset.filter_congr`,
`List.prefix_of_prefix_length_le`, `List.IsPrefix.eq_of_length`.
-/

noncomputable section

open Finset

universe u

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section TreeRec

variable {α : Type u} [Fintype α] [DecidableEq α]

/-! ### Bridges to the vertex-weighted partition function `SCClock.Zw` -/

/-- A weighted sum over configurations is a sum over the independent subsets. -/
private lemma tree_rec_sum_cfg (X : Finset (List α)) (lam : List α → ℝ)
    (f : Finset (List α) → ℝ) :
    ∑ I : Cfg X, wt X lam I * f I.1 = ∑ J ∈ indepSets (treeG α) X, (∏ u ∈ J, lam u) * f J :=
  Finset.sum_coe_sort (indepSets (treeG α) X) (fun J => (∏ u ∈ J, lam u) * f J)

/-- `hcZ = SCClock.Zw` on the tree graph. -/
private lemma tree_rec_hcZ (X : Finset (List α)) (lam : List α → ℝ) :
    hcZ X lam = SCClock.Zw (treeG α) lam X := by
  have h := tree_rec_sum_cfg X lam (fun _ => 1)
  simp only [mul_one] at h
  exact h

/-- The message is the `SCClock` occupancy of `c` in its subtree. -/
private lemma tree_rec_occMsg (S : Finset (List α)) (lam : List α → ℝ) (c : List α) :
    occMsg S lam c = SCClock.hcOcc (treeG α) lam (subtree S c) c := by
  unfold occMsg marg hcE SCClock.hcOcc SCClock.hcE
  rw [tree_rec_sum_cfg, tree_rec_hcZ]
  rfl

/-- `Zw ≥ 1` when the activities are nonnegative on the site set (the empty configuration). -/
private lemma tree_rec_one_le_Zw {X : Finset (List α)} {lam : List α → ℝ}
    (h : ∀ u ∈ X, 0 ≤ lam u) : 1 ≤ SCClock.Zw (treeG α) lam X := by
  unfold SCClock.Zw
  have := single_le_sum (f := fun J : Finset (List α) => ∏ u ∈ J, lam u)
    (fun J hJ => prod_nonneg fun u hu => h u ((SCClock.mem_indepSets.1 hJ).1 hu))
    (SCClock.empty_mem_indepSets (G := treeG α) X)
  simpa using this

/-- The empty tree has partition function `1`. -/
private lemma tree_rec_hcZ_empty (lam : List α → ℝ) : hcZ (∅ : Finset (List α)) lam = 1 := by
  rw [tree_rec_hcZ]
  unfold SCClock.Zw
  have : indepSets (treeG α) (∅ : Finset (List α)) = {∅} := by
    ext I
    rw [SCClock.mem_indepSets, mem_singleton]
    constructor
    · rintro ⟨h, -⟩; exact subset_empty.1 h
    · rintro rfl; exact ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
  rw [this, sum_singleton, prod_empty]

/-- Occupancy in closed form, `P_T(σ_z = 1) = λ_z Zw(T − N[z]) / Zw(T)` (the proof of
`SCClock.hcOcc_eq`, without its unused global sign hypothesis). -/
private lemma tree_rec_hcOcc_eq {T : Finset (List α)} {lam : List α → ℝ} {z : List α}
    (hz : z ∈ T) :
    SCClock.hcOcc (treeG α) lam T z =
      lam z * SCClock.Zw (treeG α) lam (delN (treeG α) T z) / SCClock.Zw (treeG α) lam T := by
  unfold SCClock.hcOcc SCClock.hcE
  have h := SCClock.sum_occ_mul_eq (G := treeG α) (b := lam) hz (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  rfl

/-- The vacancy of a slot: `1 − p_c = Z(sub c − c)/Z(sub c)` (both sides `1` if `c ∉ S`). -/
private lemma tree_rec_one_sub (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 ≤ lam v) (c : List α) :
    1 - occMsg S lam c = SCClock.Zw (treeG α) lam ((subtree S c).erase c) /
      SCClock.Zw (treeG α) lam (subtree S c) := by
  have hsub : ∀ u ∈ subtree S c, 0 ≤ lam u := fun u hu => hlam u (mem_filter.1 hu).1
  have hZ : SCClock.Zw (treeG α) lam (subtree S c) ≠ 0 :=
    (lt_of_lt_of_le one_pos (tree_rec_one_le_Zw hsub)).ne'
  rw [tree_rec_occMsg]
  by_cases hc : c ∈ subtree S c
  · have hdel := SCClock.Zw_delete (G := treeG α) lam hc
    rw [tree_rec_hcOcc_eq hc, eq_div_iff hZ, sub_mul, div_mul_cancel₀ _ hZ, one_mul]
    linarith
  · rw [SCClock.hcOcc_of_notMem _ hc, erase_eq_of_notMem hc, div_self hZ, sub_zero]

/-! ### Peeling off a child subtree with `cfg_split` -/

/-- If the parent of `c` is not a site of `X`, the partition function of `X` factorizes at the
subtree of `c` (`cfg_split` with `F = 1`). -/
private lemma tree_rec_split
    (H : ∀ (S : Finset (List α)) (lam : List α → ℝ) (v : List α)
      (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    (X : Finset (List α)) (lam : List α → ℝ) (c : List α) (hc : c.dropLast ∉ X) :
    hcZ X lam = hcZ (X \ subtree X c) lam * hcZ (subtree X c) lam := by
  have h := H X lam c (fun _ _ => 1)
  have h2 : ∀ I : Cfg (X \ subtree X c), ¬ (c ≠ [] ∧ c.dropLast ∈ I.1) := by
    rintro I ⟨-, hI⟩
    exact hc (mem_sdiff.1 (((mem_indepSets_iff (treeG α)).1 I.2).1 hI)).1
  have e : ∀ I : Cfg (X \ subtree X c), wt (X \ subtree X c) lam I *
      (if c ≠ [] ∧ c.dropLast ∈ I.1 then
        ∑ J : Cfg ((subtree X c).erase c), wt ((subtree X c).erase c) lam J *
          (fun _ _ => (1 : ℝ)) I.1 J.1
      else ∑ J : Cfg (subtree X c), wt (subtree X c) lam J * (fun _ _ => (1 : ℝ)) I.1 J.1) =
      wt (X \ subtree X c) lam I * hcZ (subtree X c) lam := fun I => by
    rw [if_neg (h2 I)]
    simp only [mul_one]
    rfl
  rw [sum_congr rfl fun I _ => e I] at h
  simp only [mul_one] at h
  show ∑ I : Cfg X, wt X lam I = _
  rw [h, ← sum_mul]
  rfl

/-! ### The child subtrees -/

/-- The free sites in the subtrees of the children `v ++ [i]`, `i ∈ s`. -/
private def tree_rec_U (S : Finset (List α)) (v : List α) (s : Finset α) : Finset (List α) :=
  S.filter (fun γ => ∃ i ∈ s, v ++ [i] <+: γ)

/-- The same, with the children `v ++ [i]` themselves deleted. -/
private def tree_rec_W (S : Finset (List α)) (v : List α) (s : Finset α) : Finset (List α) :=
  (tree_rec_U S v s).filter (fun γ => v.length + 1 < γ.length)

omit [Fintype α] [DecidableEq α] in
/-- Two children of `v` that are prefixes of the same word are equal. -/
private lemma tree_rec_child_eq {v γ : List α} {i j : α} (hi : v ++ [i] <+: γ)
    (hj : v ++ [j] <+: γ) : i = j := by
  have h := List.prefix_of_prefix_length_le hi hj (by simp)
  have := h.eq_of_length (by simp)
  simpa using this

omit [Fintype α] [DecidableEq α] in
private lemma tree_rec_len {v γ : List α} {i : α} (h : v ++ [i] <+: γ) :
    v.length + 1 ≤ γ.length := by
  simpa using h.length_le

omit [Fintype α] in
private lemma tree_rec_not_mem_U (S : Finset (List α)) (v : List α) (s : Finset α) :
    v ∉ tree_rec_U S v s := by
  intro h
  obtain ⟨-, i, -, hi⟩ := mem_filter.1 h
  have := tree_rec_len hi
  omega

omit [Fintype α] in
private lemma tree_rec_not_mem_W (S : Finset (List α)) (v : List α) (s : Finset α) :
    v ∉ tree_rec_W S v s :=
  fun h => tree_rec_not_mem_U S v s (mem_filter.1 h).1

private lemma tree_rec_U_sub (S : Finset (List α)) (v : List α) (s : Finset α) (j : α) :
    subtree (tree_rec_U S v (insert j s)) (v ++ [j]) = subtree S (v ++ [j]) := by
  ext γ
  simp only [subtree, tree_rec_U, mem_filter, mem_insert]
  constructor
  · rintro ⟨⟨hS, -⟩, hc⟩
    exact ⟨hS, hc⟩
  · rintro ⟨hS, hc⟩
    exact ⟨⟨hS, j, Or.inl rfl, hc⟩, hc⟩

private lemma tree_rec_U_sdiff (S : Finset (List α)) (v : List α) {s : Finset α} {j : α}
    (hj : j ∉ s) :
    tree_rec_U S v (insert j s) \ subtree (tree_rec_U S v (insert j s)) (v ++ [j]) =
      tree_rec_U S v s := by
  rw [tree_rec_U_sub]
  ext γ
  simp only [subtree, tree_rec_U, mem_sdiff, mem_filter, mem_insert]
  constructor
  · rintro ⟨⟨hS, i, hi, hp⟩, hn⟩
    rcases hi with rfl | hi
    · exact absurd ⟨hS, hp⟩ hn
    · exact ⟨hS, i, hi, hp⟩
  · rintro ⟨hS, i, hi, hp⟩
    refine ⟨⟨hS, i, Or.inr hi, hp⟩, fun ⟨_, hc⟩ => hj ?_⟩
    rw [tree_rec_child_eq hc hp]
    exact hi

private lemma tree_rec_W_sub (S : Finset (List α)) (v : List α) (s : Finset α) (j : α) :
    subtree (tree_rec_W S v (insert j s)) (v ++ [j]) = (subtree S (v ++ [j])).erase (v ++ [j]) := by
  ext γ
  simp only [subtree, tree_rec_W, tree_rec_U, mem_filter, mem_insert, mem_erase]
  constructor
  · rintro ⟨⟨⟨hS, -⟩, hl⟩, hc⟩
    refine ⟨fun h => ?_, hS, hc⟩
    subst h
    simp at hl
  · rintro ⟨hne, hS, hc⟩
    refine ⟨⟨⟨hS, j, Or.inl rfl, hc⟩, ?_⟩, hc⟩
    have h1 := tree_rec_len hc
    have h2 : (v ++ [j]).length ≠ γ.length := fun h => hne (hc.eq_of_length h).symm
    simp only [List.length_append, List.length_singleton] at h2
    omega

private lemma tree_rec_W_sdiff (S : Finset (List α)) (v : List α) {s : Finset α} {j : α}
    (hj : j ∉ s) :
    tree_rec_W S v (insert j s) \ subtree (tree_rec_W S v (insert j s)) (v ++ [j]) =
      tree_rec_W S v s := by
  rw [tree_rec_W_sub]
  ext γ
  simp only [subtree, tree_rec_W, tree_rec_U, mem_sdiff, mem_filter, mem_insert, mem_erase]
  constructor
  · rintro ⟨⟨⟨hS, i, hi, hp⟩, hl⟩, hn⟩
    rcases hi with rfl | hi
    · refine absurd ⟨fun h => ?_, hS, hp⟩ hn
      subst h
      simp at hl
    · exact ⟨⟨hS, i, hi, hp⟩, hl⟩
  · rintro ⟨⟨hS, i, hi, hp⟩, hl⟩
    refine ⟨⟨⟨hS, i, Or.inr hi, hp⟩, hl⟩, fun ⟨_, _, hc⟩ => hj ?_⟩
    rw [tree_rec_child_eq hc hp]
    exact hi

/-- `Z(⋃_{i∈s} sub(v i)) = ∏_{i∈s} Z(sub(v i))`. -/
private lemma tree_rec_prodU (S : Finset (List α)) (lam : List α → ℝ) (v : List α)
    (hsplit : ∀ (X : Finset (List α)) (c : List α), c.dropLast ∉ X →
      hcZ X lam = hcZ (X \ subtree X c) lam * hcZ (subtree X c) lam)
    (s : Finset α) :
    hcZ (tree_rec_U S v s) lam = ∏ i ∈ s, hcZ (subtree S (v ++ [i])) lam := by
  induction s using Finset.induction_on with
  | empty =>
    have : tree_rec_U S v ∅ = ∅ := by
      ext γ
      simp [tree_rec_U]
    rw [this, prod_empty, tree_rec_hcZ_empty]
  | insert j s hj ih =>
    rw [hsplit _ (v ++ [j]) (by rw [List.dropLast_concat]; exact tree_rec_not_mem_U S v _),
      tree_rec_U_sdiff S v hj, tree_rec_U_sub, ih, prod_insert hj, mul_comm]

/-- `Z(⋃_{i∈s} (sub(v i) − v i)) = ∏_{i∈s} Z(sub(v i) − v i)`. -/
private lemma tree_rec_prodW (S : Finset (List α)) (lam : List α → ℝ) (v : List α)
    (hsplit : ∀ (X : Finset (List α)) (c : List α), c.dropLast ∉ X →
      hcZ X lam = hcZ (X \ subtree X c) lam * hcZ (subtree X c) lam)
    (s : Finset α) :
    hcZ (tree_rec_W S v s) lam = ∏ i ∈ s, hcZ ((subtree S (v ++ [i])).erase (v ++ [i])) lam := by
  induction s using Finset.induction_on with
  | empty =>
    have : tree_rec_W S v ∅ = ∅ := by
      ext γ
      simp [tree_rec_W, tree_rec_U]
    rw [this, prod_empty, tree_rec_hcZ_empty]
  | insert j s hj ih =>
    rw [hsplit _ (v ++ [j]) (by rw [List.dropLast_concat]; exact tree_rec_not_mem_W S v _),
      tree_rec_W_sdiff S v hj, tree_rec_W_sub, ih, prod_insert hj, mul_comm]

/-- `T − v` is the union of the child subtrees. -/
private lemma tree_rec_erase_eq (S : Finset (List α)) (v : List α) :
    (subtree S v).erase v = tree_rec_U S v univ := by
  ext γ
  simp only [subtree, tree_rec_U, mem_erase, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hne, hS, hp⟩
    refine ⟨hS, ?_⟩
    obtain ⟨t, rfl⟩ := hp
    cases t with
    | nil => exact absurd (List.append_nil v) hne
    | cons i t => exact ⟨i, t, by simp⟩
  · rintro ⟨hS, i, hp⟩
    refine ⟨fun h => ?_, hS, (List.prefix_append v [i]).trans hp⟩
    have := tree_rec_len hp
    rw [h] at this
    omega

/-- `T − N[v]` is the union of the child subtrees with the children deleted. -/
private lemma tree_rec_delN_eq (S : Finset (List α)) (v : List α) :
    delN (treeG α) (subtree S v) v = tree_rec_W S v univ := by
  unfold delN tree_rec_W
  rw [tree_rec_erase_eq]
  refine filter_congr fun γ hγ => ?_
  obtain ⟨-, i, -, hp⟩ := mem_filter.1 hγ
  have hl := tree_rec_len hp
  change ¬ treeAdj v γ ↔ _
  constructor
  · intro hn
    refine lt_of_le_of_ne hl fun h => hn (Or.inl ⟨i, ?_⟩)
    exact (hp.eq_of_length (by simpa using h)).symm
  · rintro hlt (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · simp at hlt
    · simp at hlt
      omega

end TreeRec

/-- **TREE-REC** (node `tree_rec`; verbatim restatement of the frozen statement), from the frozen
statement `cfg_split` (hypothesis `H_cfg_split`). heat.md §1: "For `h>0`, relative to the
independent product of the child observation laws the density of the data under the parent law is
`H_v^{-1}=q_v+p_v∏H_i`. This follows by splitting according to the spin at `v`"; heat.md,
preamble: "We use `p_v` for the probability of occupancy in the descendant tree with predecessor
vacant … by bounded degree and the vacancy chain rule." The message of a free site satisfies the
hard-core recursion `p_v = λ_v∏ᵢ(1−p_{vi})/(1+λ_v∏ᵢ(1−p_{vi}))` over its children (absent children
have `p = 0`), and a deleted site has message `0`. -/
theorem tree_rec_proof
    (H_cfg_split : ∀ {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α) :
    occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0 := by
  split_ifs with hv
  · have hvT : v ∈ subtree S v := mem_filter.2 ⟨hv, List.prefix_refl v⟩
    have hsplit : ∀ (X : Finset (List α)) (c : List α), c.dropLast ∉ X →
        hcZ X lam = hcZ (X \ subtree X c) lam * hcZ (subtree X c) lam :=
      fun X c hc => tree_rec_split (fun S lam v F => H_cfg_split S lam v F) X lam c hc
    have hTnn : ∀ u ∈ (subtree S v).erase v, 0 ≤ lam u :=
      fun u hu => hlam u (mem_filter.1 (mem_of_mem_erase hu)).1
    have hDnn : ∀ u ∈ delN (treeG α) (subtree S v) v, 0 ≤ lam u :=
      fun u hu => hlam u (mem_filter.1 (mem_of_mem_erase (mem_filter.1 hu).1)).1
    have hA := tree_rec_one_le_Zw hTnn
    have hB := tree_rec_one_le_Zw hDnn
    have hP : ∏ i, (1 - occMsg S lam (v ++ [i])) =
        SCClock.Zw (treeG α) lam (delN (treeG α) (subtree S v) v) /
          SCClock.Zw (treeG α) lam ((subtree S v).erase v) := by
      rw [← tree_rec_hcZ, ← tree_rec_hcZ, tree_rec_erase_eq, tree_rec_delN_eq,
        tree_rec_prodU S lam v hsplit, tree_rec_prodW S lam v hsplit, ← prod_div_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [tree_rec_one_sub S lam hlam, tree_rec_hcZ, tree_rec_hcZ]
    simp only [parOcc]
    rw [hP, tree_rec_occMsg, tree_rec_hcOcc_eq hvT, SCClock.Zw_delete (G := treeG α) lam hvT]
    have hl := hlam v hv
    have hA0 : SCClock.Zw (treeG α) lam ((subtree S v).erase v) ≠ 0 :=
      (lt_of_lt_of_le one_pos hA).ne'
    have hS0 : SCClock.Zw (treeG α) lam ((subtree S v).erase v) +
        lam v * SCClock.Zw (treeG α) lam (delN (treeG α) (subtree S v) v) ≠ 0 := by
      have : 0 ≤ lam v * SCClock.Zw (treeG α) lam (delN (treeG α) (subtree S v) v) :=
        mul_nonneg hl (le_trans zero_le_one hB)
      linarith
    field_simp
  · rw [tree_rec_occMsg, SCClock.hcOcc_of_notMem]
    exact fun h => hv (mem_filter.1 h).1

/-- The node `tree_rec` under the §11.2 naming convention (`CritFPTAS.SCHeat.N.<node>`). -/
theorem N.tree_rec
    (H_cfg_split : ∀ {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    {α : Type u} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α) :
    occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0 :=
  tree_rec_proof H_cfg_split S lam hlam v

end CritFPTAS.SCHeat

import CritFPTAS.SCHeatDefs

/-!
# SC-HEAT node `h1_root` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §11.3 (row `h1_root`) and
§12.h1_root. This file proves the frozen statement `CritFPTAS.SCHeat.h1_root` of
`SCHeatNodes.lean` (restated verbatim below as the conclusion of `CritFPTAS.SCHeat.N.h1_root` and of
`CritFPTAS.SCHeat.h1_root_proof`) from the frozen statements of its `may_assume` entries that the
proof uses, taken as explicit hypotheses (verbatim, at universe `0`, in `may_assume` order):
`h2u`, `h9`, `weak`, `tree_rec`, `cfg_split`, `reroot` (`weak_pt` is not needed). It does **not**
import `SCHeatNodes`.

Proof (heat.md §3, second paragraph):
* **Telescoping.** `σ_o − μσ_o = Σ_{l<N} (M_l − M_{l+1})`, `M_l = E[σ_o | B_l]` (`condLev`),
  `M_0 = σ_o`, `M_N = μσ_o` past the depth.
* **(H9)** (`h9`) with the (H2) families of `h2u` on the truncated trees `trunc1 S l β'`.
* **Markov property at the level** (`h1_root_level_markov`): given `B_l = β`, the law above level `l`
  is the Gibbs law of `truncPin S l β`.
* **Ancestor expansion** (`h1_root_anc_expand`, from the one-step identity
  `μ(σ_u) = p_u (1 − μ(σ_{par u}))`, `h1_root_marg_step`, a consequence of `cfg_split`):
  `σ_u − E[σ_u | B_l] = Σ_{a≤|u|} (∏_{a<t≤|u|} (−p*_{u_t})) Y*_{u_a}`.
* **Innovations** (`h1_root_inn_expand`): `Y*_v = (1 − σ_{par v})(σ_v − p*_v)`, and `σ_v − p*_v`
  is expanded by `weak` on the subtree of `v` in `truncPin S l β`, re-rooted at `v` (`reroot`).
* **Bounds**: Hölder (`Real.inner_le_weight_mul_Lp_of_nonneg`), the level masses of the message
  route products (`SCRP.levelMass_le`, `sum_level_le`), and the geometric series in
  `θ = β d^ε < 1`.

Main declarations: `h1_root_identity` (the identity for the family `h1_root_c`), `h1_root_bound`
(the loss-free level bound), `N.h1_root` and its alias `CritFPTAS.SCHeat.h1_root_proof`.

Reused (exact names): `SCAn.Poisson.mem_indepSets_iff`, `SCAn.Poisson.hcWt_pos`, `hcD` (through
`hD`); `SCRP.parOcc`, `SCRP.levelMass_le`; `SCAng.pathW`, `SCAng.pathW_append_single`,
`SCAng.pathW_nonneg`; `SCHeatDefs.sum_level_le`, `SCHeatDefs.occMsg_nil`; `CritFPTAS.lamc_pos`;
Mathlib `Real.inner_le_weight_mul_Lp_of_nonneg`, `Finset.sum_nbij'`, `Finset.sum_fiberwise_of_maps_to`,
`Finset.sum_fiberwise_eq_sum_filter`, `Finset.sum_insertNone`, `Finset.sum_range_sub'`, `geom_sum_mul`,
`Finset.prod_Ioc_succ_top`, `Finset.sum_Ico_eq_sum_range`, `Finset.sum_range_reflect`,
`Real.rpow_pow_comm`, `Real.mul_rpow`, `Real.rpow_sub_one`, `Real.rpow_mul_natCast`,
`Real.rpow_def_of_pos`, `List.prefix_iff_eq_take`, `List.take_take`, `List.dropLast_eq_take`,
`List.take_append_of_le_length`, `List.reverseRecOn`. Adapted (copied under `h1_root_` names, not
imported, since node files are not imported by node files): the level split `h4b_level_split` of
`SCHeatN_h4b.lean` (as `h1_root_level_split`), `h4a_marg_mem`/`h4a_parOcc_mem`/`h4a_occ_mem` of
`SCHeatN_h4a.lean`, `reroot_adj` of `SCHeatN_reroot.lean`, `cfg_split_adj_parent` of
`SCHeatN_cfg_split.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section Basics

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma h1_root_cfg_sub {X : Finset (List α)} (I : Cfg X) : I.1 ⊆ X :=
  ((mem_indepSets_iff (treeG α)).1 I.2).1

lemma h1_root_cfg_indep {X : Finset (List α)} (I : Cfg X) :
    ∀ x ∈ I.1, ∀ y ∈ I.1, ¬ (treeG α).Adj x y :=
  ((mem_indepSets_iff (treeG α)).1 I.2).2

/-- The empty configuration. -/
def h1_root_empty (X : Finset (List α)) : Cfg X :=
  ⟨∅, (mem_indepSets_iff (treeG α)).2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩⟩

lemma h1_root_wt_pos {X : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ X, 0 < lam v)
    (I : Cfg X) : 0 < wt X lam I :=
  hcWt_pos (treeG α) hlam I

lemma h1_root_Z_pos {X : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ X, 0 < lam v) :
    0 < hcZ X lam :=
  sum_pos (fun I _ => h1_root_wt_pos hlam I) ⟨h1_root_empty X, mem_univ _⟩

lemma h1_root_sum_cfg (X : Finset (List α)) (lam : List α → ℝ) (f : Finset (List α) → ℝ) :
    ∑ I : Cfg X, wt X lam I * f I.1 = ∑ I ∈ indepSets (treeG α) X, (∏ v ∈ I, lam v) * f I := by
  unfold wt hcWt
  exact Finset.sum_coe_sort (indepSets (treeG α) X) (fun I => (∏ v ∈ I, lam v) * f I)

/-- A nonempty word is adjacent to its parent. -/
lemma h1_root_adj_parent {v : List α} (hv : v ≠ []) : (treeG α).Adj v.dropLast v :=
  Or.inl ⟨v.getLast hv, (List.dropLast_concat_getLast hv).symm⟩

/-- Gibbs marginals lie in `[0,1]` (adapted from `h4a_marg_mem`). -/
lemma h1_root_marg_mem (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v)
    (x : List α) : 0 ≤ marg S lam x ∧ marg S lam x ≤ 1 := by
  have hw : ∀ I : Cfg S, 0 < wt S lam I := fun I => h1_root_wt_pos hlam I
  have hZ : 0 < hcZ S lam := h1_root_Z_pos hlam
  have hind : ∀ J, 0 ≤ ind x J ∧ ind x J ≤ 1 := fun J => by
    unfold ind; split_ifs <;> norm_num
  unfold marg hcE
  constructor
  · exact div_nonneg (sum_nonneg fun I _ => mul_nonneg (hw I).le (hind _).1) hZ.le
  · rw [div_le_one hZ]
    unfold hcZ
    exact sum_le_sum fun I _ => mul_le_of_le_one_right (hw I).le (hind _).2

/-- The message of a deleted site vanishes. -/
lemma h1_root_occMsg_not_mem (X : Finset (List α)) (lam : List α → ℝ) {x : List α}
    (hx : x ∉ X) : occMsg X lam x = 0 := by
  unfold occMsg marg hcE
  have h0 : ∀ I : Cfg (subtree X x), wt (subtree X x) lam I * ind x I.1 = 0 := fun I => by
    have : x ∉ I.1 := fun h => hx (mem_filter.1 (h1_root_cfg_sub I h)).1
    simp [ind, this]
  rw [sum_congr rfl fun I _ => h0 I, sum_const_zero, zero_div]

/-- A heat tree restricted to a subset of its free sites is a heat tree. -/
lemma h1_root_heat_sub {d : ℕ} {lamLo : ℝ} {S X : Finset (List α)} {lam : List α → ℝ}
    (hS : HeatTree d lamLo S lam) (hX : X ⊆ S) : HeatTree d lamLo X lam where
  card_le := hS.card_le
  branch v hv := le_trans (card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hX hi) (hS.branch v hv)
  lam_lo v hv := hS.lam_lo v (hX hv)
  lam_hi v hv := hS.lam_hi v (hX hv)

lemma h1_root_trunc1_sub (S : Finset (List α)) (l : ℕ) (β' : Finset (List α)) :
    trunc1 S l β' ⊆ S := fun _ h => (mem_filter.1 (mem_filter.1 h).1).1

lemma h1_root_truncPin_sub (S : Finset (List α)) (l : ℕ) (β : Finset (List α)) :
    truncPin S l β ⊆ S := fun _ h => (mem_filter.1 (mem_filter.1 h).1).1

lemma h1_root_mem_truncPin {S : Finset (List α)} {l : ℕ} {β : Finset (List α)} {γ : List α} :
    γ ∈ truncPin S l β ↔ (γ ∈ S ∧ γ.length < l) ∧ ∀ s ∈ β, s.dropLast ≠ γ := by
  simp only [truncPin, mem_filter]

lemma h1_root_mem_trunc1 {S : Finset (List α)} {l : ℕ} {β : Finset (List α)} {γ : List α} :
    γ ∈ trunc1 S l β ↔ (γ ∈ S ∧ γ.length ≤ l) ∧ ∀ s ∈ β, s.dropLast ≠ γ := by
  simp only [trunc1, mem_filter]

/-- `parOcc` at activity `λ ∈ [0, λ_c]` with inputs in `[0,1]` lies in `[0, λ_c/(1+λ_c)]`
(adapted from `h4a_parOcc_mem`). -/
lemma h1_root_parOcc_mem {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d)
    (p : α → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    0 ≤ parOcc lam p ∧ parOcc lam p ≤ lamc d / (1 + lamc d) := by
  have hlc := lamc_pos hd
  have hP0 : 0 ≤ ∏ i, (1 - p i) := prod_nonneg fun i _ => by linarith [hp1 i]
  have hP1 : ∏ i, (1 - p i) ≤ 1 :=
    prod_le_one₀ (fun i _ => by linarith [hp1 i]) fun i _ => by linarith [hp0 i]
  have hx0 : 0 ≤ lam * ∏ i, (1 - p i) := mul_nonneg hl0 hP0
  have hx1 : lam * ∏ i, (1 - p i) ≤ lamc d :=
    calc lam * ∏ i, (1 - p i) ≤ lam * 1 := mul_le_mul_of_nonneg_left hP1 hl0
      _ ≤ lamc d := by linarith
  unfold parOcc
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

/-- Messages lie in `[0, β]`, `β = λ_c/(1+λ_c)` (from `tree_rec`; adapted from `h4a_occ_mem`). -/
lemma h1_root_occ_mem
    (hrec : ∀ (S : Finset (List α)) (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ v : List α,
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 < lam v ∧ lam v ≤ lamc d) (u : List α) :
    0 ≤ occMsg S lam u ∧ occMsg S lam u ≤ lamc d / (1 + lamc d) := by
  have hlc := lamc_pos hd
  rw [hrec S lam (fun v hv => (hlam v hv).1.le) u]
  split_ifs with hu
  · refine h1_root_parOcc_mem hd (hlam u hu).1.le (hlam u hu).2 _ (fun i => ?_) (fun i => ?_)
    · exact (h1_root_marg_mem _ lam (fun v hv => (hlam v (mem_filter.1 hv).1).1) _).1
    · exact (h1_root_marg_mem _ lam (fun v hv => (hlam v (mem_filter.1 hv).1).1) _).2
  · exact ⟨le_rfl, by positivity⟩

end Basics

/-! ### The Markov property at the observation level -/

section LevelMarkov

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma h1_root_adj_cross {l : ℕ} {x y : List α} (hx : l ≤ x.length) (hy : y.length < l)
    (h : treeAdj x y ∨ treeAdj y x) : x.length = l ∧ x.dropLast = y := by
  unfold treeAdj at h
  rcases h with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · simp at hy; omega
  · simp at hx ⊢; omega
  · simp at hx ⊢; omega
  · simp at hy; omega

/-- **Level split** (adapted from `h4b_level_split`): a configuration of `S` is a configuration
`L` of its part at depth `≥ l` together with a configuration of `truncPin S l (lev l L)`. -/
lemma h1_root_level_split (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ)
    (g : Finset (List α) → ℝ) :
    ∑ J ∈ indepSets (treeG α) S, (∏ v ∈ J, lam v) * g J =
      ∑ L ∈ indepSets (treeG α) (S.filter (fun γ => l ≤ γ.length)),
        (∏ v ∈ L, lam v) *
          ∑ K ∈ indepSets (treeG α) (truncPin S l (lev l L)), (∏ v ∈ K, lam v) * g (L ∪ K) := by
  have hmaps : ∀ J ∈ indepSets (treeG α) S,
      J.filter (fun γ => l ≤ γ.length) ∈
        indepSets (treeG α) (S.filter (fun γ => l ≤ γ.length)) := by
    intro J hJ
    rw [mem_indepSets_iff (treeG α)] at hJ ⊢
    exact ⟨filter_subset_filter _ hJ.1,
      fun x hx y hy => hJ.2 x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun L hL => ?_
  rw [mul_sum]
  rw [mem_indepSets_iff (treeG α)] at hL
  have hLl : ∀ γ ∈ L, l ≤ γ.length := fun γ hγ => (mem_filter.1 (hL.1 hγ)).2
  have hLS : ∀ γ ∈ L, γ ∈ S := fun γ hγ => (mem_filter.1 (hL.1 hγ)).1
  refine sum_nbij' (fun J => J.filter (fun γ => γ.length < l)) (fun K => L ∪ K) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    rw [mem_filter, mem_indepSets_iff (treeG α)] at hJ
    obtain ⟨⟨hJS, hJi⟩, hJL⟩ := hJ
    rw [mem_indepSets_iff (treeG α)]
    refine ⟨fun γ hγ => ?_, fun x hx y hy => hJi x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩
    rw [mem_filter] at hγ
    rw [h1_root_mem_truncPin]
    refine ⟨⟨hJS hγ.1, hγ.2⟩, fun s hs hsγ => ?_⟩
    rw [lev, mem_filter] at hs
    have hsJ : s ∈ J := by
      rw [← hJL] at hs
      exact (mem_filter.1 hs.1).1
    have hs0 : s ≠ [] := by
      intro h
      rw [h] at hs
      simp at hs
      omega
    apply hJi γ hγ.1 s hsJ
    show treeAdj γ s
    left
    exact ⟨s.getLast hs0, by rw [← hsγ, List.dropLast_append_getLast hs0]⟩
  · intro K hK
    rw [mem_indepSets_iff (treeG α)] at hK
    rw [mem_filter, mem_indepSets_iff (treeG α)]
    refine ⟨⟨union_subset (fun γ hγ => hLS γ hγ) (fun γ hγ => ?_), ?_⟩, ?_⟩
    · exact (h1_root_mem_truncPin.1 (hK.1 hγ)).1.1
    · intro x hx y hy hxy
      rw [mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hL.2 x hx y hy hxy
      · have hyA := h1_root_mem_truncPin.1 (hK.1 hy)
        obtain ⟨h1, h2⟩ := h1_root_adj_cross (hLl x hx) hyA.1.2 (Or.inl hxy)
        exact hyA.2 x (mem_filter.2 ⟨hx, h1⟩) h2
      · have hxA := h1_root_mem_truncPin.1 (hK.1 hx)
        obtain ⟨h1, h2⟩ := h1_root_adj_cross (hLl y hy) hxA.1.2 (Or.inr hxy)
        exact hxA.2 y (mem_filter.2 ⟨hy, h1⟩) h2
      · exact hK.2 x hx y hy hxy
    · ext γ
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hγ | hγ, hl⟩
        · exact hγ
        · exact absurd hl (not_le.2 (h1_root_mem_truncPin.1 (hK.1 hγ)).1.2)
      · intro hγ
        exact ⟨Or.inl hγ, hLl γ hγ⟩
  · intro J hJ
    rw [mem_filter] at hJ
    rw [← hJ.2]
    ext γ
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hl : l ≤ γ.length
      · exact Or.inl ⟨h, hl⟩
      · exact Or.inr ⟨h, by omega⟩
  · intro K hK
    rw [mem_indepSets_iff (treeG α)] at hK
    ext γ
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hγ | hγ, hl⟩
      · exact absurd (hLl γ hγ) (not_le.2 hl)
      · exact hγ
    · intro hγ
      exact ⟨Or.inr hγ, (h1_root_mem_truncPin.1 (hK.1 hγ)).1.2⟩
  · intro J hJ
    have hLJ : L ∪ J.filter (fun γ => γ.length < l) = J := by
      rw [mem_filter] at hJ
      rw [← hJ.2]
      ext γ
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hl : l ≤ γ.length
        · exact Or.inl ⟨h, hl⟩
        · exact Or.inr ⟨h, by omega⟩
    have hdisj : Disjoint L (J.filter (fun γ => γ.length < l)) :=
      disjoint_left.2 fun γ hγL hγ => absurd (hLl γ hγL) (not_le.2 (mem_filter.1 hγ).2)
    calc (∏ v ∈ J, lam v) * g J
        = (∏ v ∈ L ∪ J.filter (fun γ => γ.length < l), lam v) *
            g (L ∪ J.filter (fun γ => γ.length < l)) := by rw [hLJ]
      _ = _ := by rw [prod_union hdisj]; ring

/-- **The Markov property at level `l`** (heat.md (H9): "By the Markov property"): conditionally on
the level-`l` spins, the law above level `l` is the Gibbs law of `truncPin S l β`. -/
lemma h1_root_level_markov (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v)
    (l : ℕ) (I₀ : Cfg S) (φ : Finset (List α) → ℝ) :
    condLev S lam l (fun J => φ (J.filter (fun γ => γ.length < l))) (lev l I₀.1) =
      hcE (truncPin S l (lev l I₀.1)) lam φ := by
  set β := lev l I₀.1 with hβ
  set T := truncPin S l β with hT
  set P := ∑ L ∈ (indepSets (treeG α) (S.filter (fun γ => l ≤ γ.length))).filter
    (fun L => lev l L = β), ∏ v ∈ L, lam v with hP
  have key : ∀ ψ : Finset (List α) → ℝ,
      (∑ I : Cfg S, if lev l I.1 = β then wt S lam I * ψ (I.1.filter (fun γ => γ.length < l))
        else 0) = P * ∑ K ∈ indepSets (treeG α) T, (∏ v ∈ K, lam v) * ψ K := by
    intro ψ
    have h1 : (∑ I : Cfg S, if lev l I.1 = β then
          wt S lam I * ψ (I.1.filter (fun γ => γ.length < l)) else 0) =
        ∑ I : Cfg S, wt S lam I *
          (if lev l I.1 = β then ψ (I.1.filter (fun γ => γ.length < l)) else 0) := by
      refine sum_congr rfl fun I _ => ?_
      split_ifs <;> simp
    rw [h1, h1_root_sum_cfg (f := fun J =>
      if lev l J = β then ψ (J.filter (fun γ => γ.length < l)) else 0), h1_root_level_split S lam l,
      hP, sum_mul, sum_filter]
    refine sum_congr rfl fun L hL => ?_
    rw [mem_indepSets_iff (treeG α)] at hL
    have hLl : ∀ γ ∈ L, l ≤ γ.length := fun γ hγ => (mem_filter.1 (hL.1 hγ)).2
    have hK : ∀ K ∈ indepSets (treeG α) (truncPin S l (lev l L)),
        lev l (L ∪ K) = lev l L ∧ (L ∪ K).filter (fun γ => γ.length < l) = K := by
      intro K hK
      have hKl : ∀ γ ∈ K, γ.length < l := fun γ hγ =>
        (h1_root_mem_truncPin.1 ((((mem_indepSets_iff (treeG α)).1 hK).1) hγ)).1.2
      constructor
      · ext γ
        simp only [lev, mem_filter, mem_union]
        constructor
        · rintro ⟨hγ | hγ, hl⟩
          · exact ⟨hγ, hl⟩
          · exact absurd hl (ne_of_lt (hKl γ hγ))
        · rintro ⟨hγ, hl⟩
          exact ⟨Or.inl hγ, hl⟩
      · ext γ
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hγ | hγ, hl⟩
          · exact absurd (hLl γ hγ) (not_le.2 hl)
          · exact hγ
        · intro hγ
          exact ⟨Or.inr hγ, hKl γ hγ⟩
    split_ifs with hLβ
    · have hT' : truncPin S l (lev l L) = T := by rw [hLβ]
      rw [hT']
      congr 1
      refine sum_congr rfl fun K hKm => ?_
      obtain ⟨h1, h2⟩ := hK K (by rw [hT']; exact hKm)
      rw [h1, if_pos hLβ, h2]
    · rw [sum_eq_zero fun K hKm => ?_, mul_zero]
      obtain ⟨h1, _⟩ := hK K hKm
      rw [h1, if_neg hLβ, mul_zero]
  have hPpos : 0 < P := by
    have hL0 : I₀.1.filter (fun γ => l ≤ γ.length) ∈
        (indepSets (treeG α) (S.filter (fun γ => l ≤ γ.length))).filter (fun L => lev l L = β) := by
      rw [mem_filter, mem_indepSets_iff (treeG α)]
      refine ⟨⟨filter_subset_filter _ (h1_root_cfg_sub I₀), fun x hx y hy =>
        h1_root_cfg_indep I₀ x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩, ?_⟩
      rw [hβ]
      ext γ
      simp only [lev, mem_filter]
      constructor
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨h, by omega⟩, h'⟩
    have hnn : ∀ L ∈ (indepSets (treeG α) (S.filter (fun γ => l ≤ γ.length))).filter
        (fun L => lev l L = β), 0 ≤ ∏ v ∈ L, lam v := fun L hL => by
      have hLS := ((mem_indepSets_iff (treeG α)).1 (mem_filter.1 hL).1).1
      exact prod_nonneg fun v hv => (hlam v (mem_filter.1 (hLS hv)).1).le
    have hpos0 : 0 < ∏ v ∈ I₀.1.filter (fun γ => l ≤ γ.length), lam v :=
      prod_pos fun v hv => hlam v (h1_root_cfg_sub I₀ (mem_filter.1 hv).1)
    exact lt_of_lt_of_le hpos0 (single_le_sum hnn hL0)
  have hnum := key φ
  have hden := key (fun _ => 1)
  unfold condLev hcE hcZ
  have hden' : (∑ I : Cfg S, if lev l I.1 = β then wt S lam I else 0) =
      ∑ I : Cfg S, if lev l I.1 = β then wt S lam I * (fun _ => (1 : ℝ))
        (I.1.filter (fun γ => γ.length < l)) else 0 := by
    refine sum_congr rfl fun I _ => ?_
    simp
  rw [hden', hnum, hden, h1_root_sum_cfg T lam φ]
  have hZT : ∑ I : Cfg T, wt T lam I = ∑ K ∈ indepSets (treeG α) T, (∏ v ∈ K, lam v) * 1 := by
    rw [← h1_root_sum_cfg T lam (fun _ => 1)]; simp
  rw [hZT]
  exact mul_div_mul_left _ _ hPpos.ne'

end LevelMarkov

/-! ### The one-step identity and the ancestor expansion -/

section Ancestors

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **One-step identity** `μ(σ_u) = p_u (1 − μ(σ_{par u}))` (heat.md §3: "recursively expand each
ancestor difference"), from `cfg_split` at `u`. -/
lemma h1_root_marg_step
    (hsplit : ∀ (S : Finset (List α)) (lam : List α → ℝ) (v : List α)
      (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    (T : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ T, 0 < lam v) (u : List α)
    (hu : u ≠ []) :
    marg T lam u = occMsg T lam u * (1 - marg T lam u.dropLast) := by
  set Y := subtree T u with hY
  have hYp : ∀ v ∈ Y, 0 < lam v := fun v hv => hlam v (mem_filter.1 hv).1
  have hZT := h1_root_Z_pos hlam
  have hZY := h1_root_Z_pos hYp
  set Q := ∑ A : Cfg (T \ Y), wt (T \ Y) lam A * (if u.dropLast ∈ A.1 then 0 else 1) with hQ
  have hpar_notY : u.dropLast ∉ Y := by
    intro h
    have h' := (mem_filter.1 h).2
    have := h'.length_le
    have h2 : u.dropLast.length = u.length - 1 := List.length_dropLast
    have h3 : 0 < u.length := List.length_pos_iff.2 hu
    omega
  have e1 : ∑ I : Cfg T, wt T lam I * ind u I.1 =
      (∑ J : Cfg Y, wt Y lam J * ind u J.1) * Q := by
    have h := hsplit T lam u (fun _ B => ind u B)
    have lhs : ∑ I : Cfg T, wt T lam I * ind u (I.1 ∩ subtree T u) =
        ∑ I : Cfg T, wt T lam I * ind u I.1 := by
      refine sum_congr rfl fun I _ => ?_
      congr 1
      unfold ind
      have : u ∈ I.1 ∩ subtree T u ↔ u ∈ I.1 :=
        ⟨fun h => (mem_inter.1 h).1, fun h => mem_inter.2
          ⟨h, mem_filter.2 ⟨h1_root_cfg_sub I h, List.prefix_refl u⟩⟩⟩
      simp only [this]
    rw [lhs] at h
    rw [h, hQ, mul_sum]
    refine sum_congr rfl fun A _ => ?_
    have hz : ∑ J : Cfg ((subtree T u).erase u), wt ((subtree T u).erase u) lam J * ind u J.1 =
        0 := sum_eq_zero fun J _ => by
      have : u ∉ J.1 := fun h => (mem_erase.1 (h1_root_cfg_sub J h)).1 rfl
      simp [ind, this]
    by_cases hA : u.dropLast ∈ A.1
    · rw [if_pos ⟨hu, hA⟩, if_pos hA, hz]; ring
    · rw [if_neg (fun h => hA h.2), if_neg hA]; ring
  have e2 : ∑ I : Cfg T, wt T lam I * (1 - ind u.dropLast I.1) = hcZ Y lam * Q := by
    have h := hsplit T lam u (fun A _ => 1 - ind u.dropLast A)
    have lhs : ∑ I : Cfg T, wt T lam I * (1 - ind u.dropLast (I.1 \ subtree T u)) =
        ∑ I : Cfg T, wt T lam I * (1 - ind u.dropLast I.1) := by
      refine sum_congr rfl fun I _ => ?_
      congr 2
      unfold ind
      have : u.dropLast ∈ I.1 \ subtree T u ↔ u.dropLast ∈ I.1 :=
        ⟨fun h => (mem_sdiff.1 h).1, fun h => mem_sdiff.2 ⟨h, hpar_notY⟩⟩
      simp only [this]
    rw [lhs] at h
    rw [h, hQ, mul_sum]
    refine sum_congr rfl fun A _ => ?_
    by_cases hA : u.dropLast ∈ A.1
    · rw [if_pos ⟨hu, hA⟩, if_pos hA]
      simp [ind, hA]
    · rw [if_neg (fun h => hA h.2), if_neg hA]
      unfold hcZ
      simp only [ind, if_neg hA, sub_zero, mul_one]
      ring
  have hm1 : 1 - marg T lam u.dropLast = (hcZ Y lam * Q) / hcZ T lam := by
    rw [← e2]
    have hZ' : (∑ I : Cfg T, wt T lam I) ≠ 0 := hZT.ne'
    unfold marg hcE hcZ
    rw [eq_div_iff hZ', sub_mul, div_mul_cancel₀ _ hZ', one_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun I _ => by ring
  rw [hm1]
  unfold occMsg marg hcE
  rw [e1]
  rw [← hY]
  field_simp

/-- Signed products along the ancestors: `∏_{a<t≤|u|} (−p*_{u_t})`. -/
def h1_root_pi (T : Finset (List α)) (lam : List α → ℝ) (u : List α) (a : ℕ) : ℝ :=
  ∏ t ∈ Ioc a u.length, (-occMsg T lam (u.take t))

/-- **Ancestor expansion** (heat.md §3): `σ_u − μσ_u = Σ_{a≤|u|} (∏_{a<t≤|u|}(−p_{u_t})) Y_{u_a}`
with the innovations `Y_v = σ_v − p_v(1 − σ_{par v})` (`Ysh`). -/
lemma h1_root_anc_expand (T : Finset (List α)) (lam : List α → ℝ)
    (hstep : ∀ u : List α, u ≠ [] → marg T lam u = occMsg T lam u * (1 - marg T lam u.dropLast))
    (J : Finset (List α)) (u : List α) :
    ind u J - marg T lam u =
      ∑ a ∈ range (u.length + 1), h1_root_pi T lam u a * Ysh T lam (u.take a) J := by
  induction u using List.reverseRecOn with
  | nil =>
    simp [h1_root_pi, Ysh, parInd, occMsg_nil]
  | append_singleton w x ih =>
    have hu : w ++ [x] ≠ [] := by simp
    rw [hstep _ hu, List.dropLast_concat]
    rw [List.length_append, List.length_singleton, sum_range_succ]
    have htake : (w ++ [x]).take (w.length + 1) = w ++ [x] := List.take_of_length_le (by simp)
    have hlast : h1_root_pi T lam (w ++ [x]) (w.length + 1) = 1 := by
      unfold h1_root_pi; simp
    have hrest : ∀ a ∈ range (w.length + 1),
        h1_root_pi T lam (w ++ [x]) a * Ysh T lam ((w ++ [x]).take a) J =
          -occMsg T lam (w ++ [x]) * (h1_root_pi T lam w a * Ysh T lam (w.take a) J) := by
      intro a ha
      have ha' : a ≤ w.length := Nat.lt_succ_iff.1 (mem_range.1 ha)
      rw [List.take_append_of_le_length ha']
      unfold h1_root_pi
      rw [List.length_append, List.length_singleton, prod_Ioc_succ_top ha', htake]
      have : ∀ t ∈ Ioc a w.length, -occMsg T lam ((w ++ [x]).take t) =
          -occMsg T lam (w.take t) := fun t ht => by
        rw [List.take_append_of_le_length (mem_Ioc.1 ht).2]
      rw [prod_congr rfl this]
      ring
    rw [sum_congr rfl hrest, ← mul_sum, ← ih, hlast, htake]
    have hp : parInd (w ++ [x]) J = ind w J := by
      unfold parInd ind
      simp
    unfold Ysh
    rw [hp]
    ring

end Ancestors

/-! ### Innovations: the weak estimate below each vertex, re-rooted -/

section Innovations

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The re-rooted occupied set: `K ∩ subtree(v)`, shifted by `γ ↦ γ.drop |v|`. -/
def h1_root_sh (v : List α) (K : Finset (List α)) : Finset (List α) :=
  (K.filter (fun γ => v <+: γ)).image (fun γ => γ.drop v.length)

/-- Tree adjacency is invariant under prefixing (as `reroot_adj`). -/
lemma h1_root_adj_append (v x y : List α) :
    (treeG α).Adj (v ++ x) (v ++ y) ↔ (treeG α).Adj x y := by
  show treeAdj (v ++ x) (v ++ y) ↔ treeAdj x y
  unfold treeAdj
  simp only [List.append_assoc, List.append_cancel_left_eq]

lemma h1_root_eq_append_drop {v γ : List α} (h : v <+: γ) : γ = v ++ γ.drop v.length :=
  (List.prefix_iff_eq_append.1 h).symm

lemma h1_root_sh_mem (T : Finset (List α)) (v : List α) (J : Cfg T) :
    h1_root_sh v J.1 ∈ indepSets (treeG α) (shiftS T v) := by
  rw [mem_indepSets_iff (treeG α)]
  constructor
  · intro x hx
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hx
    rw [mem_filter] at hγ
    unfold shiftS
    exact mem_image.2 ⟨γ, mem_filter.2 ⟨h1_root_cfg_sub J hγ.1, hγ.2⟩, rfl⟩
  · intro x hx y hy hxy
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hx
    obtain ⟨δ, hδ, rfl⟩ := mem_image.1 hy
    rw [mem_filter] at hγ hδ
    have h := (h1_root_adj_append v _ _).2 hxy
    rw [← h1_root_eq_append_drop hγ.2, ← h1_root_eq_append_drop hδ.2] at h
    exact h1_root_cfg_indep J γ hγ.1 δ hδ.1 h

lemma h1_root_sh_erase (v : List α) (K : Finset (List α)) {z : List α} (hz : v <+: z) :
    h1_root_sh v (K.erase z) = (h1_root_sh v K).erase (z.drop v.length) := by
  ext x
  simp only [h1_root_sh, mem_image, mem_filter, mem_erase]
  constructor
  · rintro ⟨γ, ⟨⟨hγz, hγK⟩, hvγ⟩, rfl⟩
    refine ⟨fun h => hγz ?_, γ, ⟨hγK, hvγ⟩, rfl⟩
    rw [h1_root_eq_append_drop hvγ, h1_root_eq_append_drop hz, h]
  · rintro ⟨hxz, γ, ⟨hγK, hvγ⟩, rfl⟩
    exact ⟨γ, ⟨⟨fun h => hxz (by rw [h]), hγK⟩, hvγ⟩, rfl⟩

lemma h1_root_ind_sh (v : List α) (K : Finset (List α)) :
    ind [] (h1_root_sh v K) = ind v K := by
  unfold ind
  have : [] ∈ h1_root_sh v K ↔ v ∈ K := by
    simp only [h1_root_sh, mem_image, mem_filter]
    constructor
    · rintro ⟨γ, ⟨hγK, hvγ⟩, hd⟩
      have := h1_root_eq_append_drop hvγ
      rw [hd, List.append_nil] at this
      rwa [this] at hγK
    · intro h
      exact ⟨v, ⟨h, List.prefix_refl v⟩, by simp⟩
  simp only [this]

/-- Locality of the heat-bath residual: inside the subtree of `v`, with the parent of `v` vacant. -/
lemma h1_root_hD_filter (lam : List α → ℝ) {v z : List α} (hvz : v <+: z) (K : Finset (List α))
    (hK : ¬ (v ≠ [] ∧ v.dropLast ∈ K)) :
    hD lam z (K.filter (fun γ => v <+: γ)) = hD lam z K := by
  unfold hD hcD
  have h1 : z ∈ K.filter (fun γ => v <+: γ) ↔ z ∈ K :=
    ⟨fun h => (mem_filter.1 h).1, fun h => mem_filter.2 ⟨h, hvz⟩⟩
  have h2 : (∀ w ∈ K.filter (fun γ => v <+: γ), ¬ (treeG α).Adj z w) ↔
      (∀ w ∈ K, ¬ (treeG α).Adj z w) := by
    constructor
    · intro h w hw hzw
      have hzw' : (∃ i, w = z ++ [i]) ∨ (∃ i, z = w ++ [i]) := hzw
      rcases hzw' with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact h _ (mem_filter.2 ⟨hw, hvz.trans (List.prefix_append z [i])⟩) hzw
      · rcases List.prefix_concat_iff.1 hvz with h' | h'
        · apply hK
          subst h'
          exact ⟨by simp, by simpa using hw⟩
        · exact h w (mem_filter.2 ⟨hw, h'⟩) hzw
    · intro h w hw
      exact h w (mem_filter.1 hw).1
  simp only [h1, h2]

/-- **Innovation expansion** (heat.md §3: "Use the weaker block estimate on each innovation below
its own vertex"; "multiplying the expansion by the vacancy indicator of that parent"):
`Y_v = (1 − σ_{par v}) Σ_{z ⪰ v} c^{(v)}_z D_z`, with `c^{(v)}` any heat-bath family of the root
observable of the re-rooted subtree of `v`. -/
lemma h1_root_inn_expand (T : Finset (List α)) (lam : List α → ℝ) (v : List α)
    (hocc : occMsg T lam v = marg (shiftS T v) (shiftL lam v) [])
    (hhD : ∀ (γ : List α) (K : Finset (List α)), K ⊆ subtree T v →
      hD lam (v ++ γ) K = hD (shiftL lam v) γ (K.image (fun δ => δ.drop v.length)))
    (Wv : List α → Finset (List α) → ℝ)
    (hWv : ∀ I' : Cfg (shiftS T v), ind [] I'.1 - marg (shiftS T v) (shiftL lam v) [] =
      ∑ z' ∈ shiftS T v, Wv z' (I'.1.erase z') * hD (shiftL lam v) z' I'.1)
    (J : Cfg T) :
    Ysh T lam v J.1 = ∑ z ∈ subtree T v,
      (1 - parInd v J.1) * Wv (z.drop v.length) (h1_root_sh v (J.1.erase z)) * hD lam z J.1 := by
  by_cases hp : v ≠ [] ∧ v.dropLast ∈ J.1
  · have hpar : parInd v J.1 = 1 := by unfold parInd; rw [if_pos hp]
    have hv : v ∉ J.1 := fun h => h1_root_cfg_indep J _ hp.2 _ h (h1_root_adj_parent hp.1)
    unfold Ysh
    rw [hpar]
    simp [ind, hv]
  · have hpar : parInd v J.1 = 0 := by unfold parInd; rw [if_neg hp]
    have h := hWv ⟨h1_root_sh v J.1, h1_root_sh_mem T v J⟩
    simp only at h
    rw [h1_root_ind_sh, ← hocc] at h
    unfold Ysh
    rw [hpar, sub_zero, mul_one, h]
    have hinj : ∀ x ∈ subtree T v, ∀ y ∈ subtree T v,
        x.drop v.length = y.drop v.length → x = y := by
      intro x hx y hy hxy
      rw [h1_root_eq_append_drop (mem_filter.1 hx).2, h1_root_eq_append_drop (mem_filter.1 hy).2,
        hxy]
    unfold shiftS
    rw [sum_image hinj]
    refine sum_congr rfl fun z hz => ?_
    have hvz : v <+: z := (mem_filter.1 hz).2
    rw [h1_root_sh_erase v J.1 hvz, one_mul]
    congr 1
    have hsub : J.1.filter (fun γ => v <+: γ) ⊆ subtree T v := fun γ hγ =>
      mem_filter.2 ⟨h1_root_cfg_sub J (mem_filter.1 hγ).1, (mem_filter.1 hγ).2⟩
    have h2 := hhD (z.drop v.length) _ hsub
    rw [← h1_root_eq_append_drop hvz] at h2
    unfold h1_root_sh
    rw [← h2, h1_root_hD_filter lam hvz J.1 hp]

end Innovations

/-! ### Facts on heat-bath residuals, levels and parent spins -/

section Facts

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma h1_root_hD_blocked (lam : List α → ℝ) {z w : List α} {K : Finset (List α)} (hz : z ∉ K)
    (hw : w ∈ K) (hzw : (treeG α).Adj z w) : hD lam z K = 0 := by
  unfold hD hcD
  rw [if_neg hz, if_neg (fun h => h w hw hzw)]
  ring

/-- A level-`l` site with an occupied child has `D = 0` ("Level-`l` vacancies forced by the pins
give zero terms"). -/
lemma h1_root_hD_trunc1 (lam : List α → ℝ) (S : Finset (List α)) (I : Cfg S) {l : ℕ}
    {s : List α} (hs : s ∈ level S l) (hsn : s ∉ trunc1 S l (lev (l + 1) I.1)) :
    hD lam s I.1 = 0 := by
  have hsS := (mem_filter.1 hs).1
  have hsl := (mem_filter.1 hs).2
  rw [h1_root_mem_trunc1] at hsn
  push Not at hsn
  obtain ⟨t, ht, hts⟩ := hsn ⟨hsS, hsl.le⟩
  have htI : t ∈ I.1 := (mem_filter.1 ht).1
  have htl : t.length = l + 1 := (mem_filter.1 ht).2
  have ht0 : t ≠ [] := by
    intro h
    rw [h] at htl
    simp at htl
  have hadj : (treeG α).Adj s t := by rw [← hts]; exact h1_root_adj_parent ht0
  have hsI : s ∉ I.1 := fun h => h1_root_cfg_indep I s h t htI hadj
  exact h1_root_hD_blocked lam hsI htI hadj

/-- Above the level, `D` only sees the configuration above the level. -/
lemma h1_root_hD_trunc (lam : List α → ℝ) (S : Finset (List α)) (I : Cfg S) {l : ℕ}
    {z : List α} (hz : z ∈ truncPin S l (lev l I.1)) :
    hD lam z (I.1.filter (fun γ => γ.length < l)) = hD lam z I.1 := by
  rw [h1_root_mem_truncPin] at hz
  obtain ⟨⟨_, hzl⟩, hzβ⟩ := hz
  unfold hD hcD
  have h1 : z ∈ I.1.filter (fun γ => γ.length < l) ↔ z ∈ I.1 :=
    ⟨fun h => (mem_filter.1 h).1, fun h => mem_filter.2 ⟨h, hzl⟩⟩
  have h2 : (∀ w ∈ I.1.filter (fun γ => γ.length < l), ¬ (treeG α).Adj z w) ↔
      (∀ w ∈ I.1, ¬ (treeG α).Adj z w) := by
    constructor
    · intro h w hw hzw
      have hzw' : (∃ i, w = z ++ [i]) ∨ (∃ i, z = w ++ [i]) := hzw
      rcases hzw' with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · by_cases hl : (z ++ [i]).length < l
        · exact h _ (mem_filter.2 ⟨hw, hl⟩) hzw
        · have hl' : (z ++ [i]).length = l := by simp at hl ⊢; omega
          exact hzβ _ (mem_filter.2 ⟨hw, hl'⟩) (by simp)
      · exact h _ (mem_filter.2 ⟨hw, by simp at hzl; omega⟩) hzw
    · intro h w hw
      exact h w (mem_filter.1 hw).1
  simp only [h1, h2]

lemma h1_root_lev_erase (k : ℕ) (z : List α) (J : Finset (List α)) :
    lev k (J.erase z) = (lev k J).erase z := filter_erase _ _ _

lemma h1_root_lev_erase_ne {k : ℕ} {z : List α} (hz : z.length ≠ k) (J : Finset (List α)) :
    lev k (J.erase z) = lev k J := by
  rw [h1_root_lev_erase]
  exact erase_eq_of_notMem fun h => hz (mem_filter.1 h).2

lemma h1_root_parInd_eq {x : List α} {J J' : Finset (List α)}
    (h : x ≠ [] → (x.dropLast ∈ J ↔ x.dropLast ∈ J')) : parInd x J = parInd x J' := by
  unfold parInd
  by_cases hx : x = []
  · simp [hx]
  · simp only [ne_eq, hx, not_false_eq_true, true_and, h hx]

/-- The level data of a configuration of `S` are admissible data for `trunc1`. -/
lemma h1_root_lev_sub_trunc1 (S : Finset (List α)) (I : Cfg S) (l : ℕ) :
    lev l I.1 ⊆ level (trunc1 S l (lev (l + 1) I.1)) l := by
  intro s hs
  have hsI := (mem_filter.1 hs).1
  have hsl := (mem_filter.1 hs).2
  refine mem_filter.2 ⟨h1_root_mem_trunc1.2 ⟨⟨h1_root_cfg_sub I hsI, hsl.le⟩, fun t ht hts => ?_⟩,
    hsl⟩
  have htI := (mem_filter.1 ht).1
  have htl := (mem_filter.1 ht).2
  have ht0 : t ≠ [] := by
    intro h
    rw [h] at htl
    simp at htl
  exact h1_root_cfg_indep I s hsI t htI (by rw [← hts]; exact h1_root_adj_parent ht0)

/-- The part of a configuration above the level is a configuration of `truncPin`. -/
lemma h1_root_up_mem (S : Finset (List α)) (I : Cfg S) (l : ℕ) :
    I.1.filter (fun γ => γ.length < l) ∈ indepSets (treeG α) (truncPin S l (lev l I.1)) := by
  rw [mem_indepSets_iff (treeG α)]
  refine ⟨fun γ hγ => ?_, fun x hx y hy =>
    h1_root_cfg_indep I x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩
  rw [h1_root_mem_truncPin]
  refine ⟨⟨h1_root_cfg_sub I (mem_filter.1 hγ).1, (mem_filter.1 hγ).2⟩, fun s hs hsγ => ?_⟩
  have hsI := (mem_filter.1 hs).1
  have hsl := (mem_filter.1 hs).2
  have hγl := (mem_filter.1 hγ).2
  have hs0 : s ≠ [] := by
    intro h
    rw [h] at hsl
    simp at hsl
    omega
  exact h1_root_cfg_indep I γ (mem_filter.1 hγ).1 s hsI (by rw [← hsγ]; exact h1_root_adj_parent hs0)

/-- Rearranging the triple sum (shell sites, ancestor depths, tested sites). -/
lemma h1_root_rearrange (X T : Finset (List α)) (l : ℕ) (hX : ∀ s ∈ X, s.length = l)
    (hT : ∀ z ∈ T, z.length < l) (F : List α → ℕ → List α → ℝ) :
    ∑ s ∈ X, ∑ a ∈ range l, ∑ z ∈ T.filter (fun z => s.take a <+: z), F s a z =
      ∑ z ∈ T, ∑ a ∈ range (z.length + 1),
        ∑ s ∈ X.filter (fun s => s.take a = z.take a), F s a z := by
  simp_rw [sum_filter]
  rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_comm]
  have hzl := hT z hz
  have hiff : ∀ a ∈ range l, ∀ s ∈ X, (s.take a <+: z ↔ s.take a = z.take a) := by
    intro a ha s hs
    have hsa : (s.take a).length = a := by
      rw [List.length_take, hX s hs]
      exact min_eq_left (le_of_lt (mem_range.1 ha))
    constructor
    · intro h
      have := List.prefix_iff_eq_take.1 h
      rwa [hsa] at this
    · intro h
      rw [h]
      exact List.take_prefix a z
  have e : ∀ a ∈ range l, (∑ s ∈ X, if s.take a <+: z then F s a z else 0) =
      ∑ s ∈ X, if s.take a = z.take a then F s a z else 0 := by
    intro a ha
    refine sum_congr rfl fun s hs => ?_
    by_cases h : s.take a <+: z
    · rw [if_pos h, if_pos ((hiff a ha s hs).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hiff a ha s hs).2 h'))]
  rw [sum_congr rfl e]
  symm
  apply sum_subset (range_subset_range.2 (by omega))
  intro a ha hna
  apply sum_eq_zero
  intro s hs
  rw [if_neg]
  intro h
  have h1 := congrArg List.length h
  rw [List.length_take, List.length_take, hX s hs] at h1
  simp only [mem_range] at ha hna
  omega

end Facts

/-! ### The coefficient family -/

section Family

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The ancestor coefficient `G_v` of heat.md §3 at shell `l`: the level coefficients of the
descendants `s` of `v` at level `l`, times `p_s` and the signed posterior products. -/
def h1_root_G (S : Finset (List α)) (lam : List α → ℝ)
    (A : ℕ → Finset (List α) → List α → Finset (List α) → ℝ) (l : ℕ) (β β' : Finset (List α))
    (v : List α) : ℝ :=
  ∑ s ∈ (level S l).filter (fun s => s.take v.length = v),
    A l β' s (β.erase s) * occMsg (trunc1 S l β') lam s *
      h1_root_pi (truncPin S l β) lam s.dropLast v.length

/-- The contribution of shell `l` and ancestor depth `a` to the coefficient of `D_z`. -/
def h1_root_Y (S : Finset (List α)) (lam : List α → ℝ)
    (A : ℕ → Finset (List α) → List α → Finset (List α) → ℝ)
    (W : ℕ → Finset (List α) → List α → List α → Finset (List α) → ℝ) (l a : ℕ) (z : List α)
    (J : Finset (List α)) : ℝ :=
  if z ∈ truncPin S l (lev l J) then
    (1 - parInd (z.take a) J) *
      W l (lev l J) (z.take a) (z.drop a)
        (h1_root_sh (z.take a) (J.filter (fun γ => γ.length < l))) *
      h1_root_G S lam A l (lev l J) (lev (l + 1) J) (z.take a)
  else 0

/-- The direct coefficient (the first sum of (H9) at `l = |z|`). -/
def h1_root_dir (S : Finset (List α)) (A : ℕ → Finset (List α) → List α → Finset (List α) → ℝ)
    (z : List α) (J : Finset (List α)) : ℝ :=
  if z ∈ trunc1 S z.length (lev (z.length + 1) J) then
    A z.length (lev (z.length + 1) J) z (lev z.length J) else 0

/-- **The (H1) coefficient family** for the root observable. -/
def h1_root_c (S : Finset (List α)) (lam : List α → ℝ)
    (A : ℕ → Finset (List α) → List α → Finset (List α) → ℝ)
    (W : ℕ → Finset (List α) → List α → List α → Finset (List α) → ℝ) (N : ℕ) (z : List α)
    (J : Finset (List α)) : ℝ :=
  h1_root_dir S A z J - ∑ l ∈ range N, ∑ a ∈ range (z.length + 1), h1_root_Y S lam A W l a z J

lemma h1_root_condLev_zero (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v)
    (I : Cfg S) : condLev S lam 0 (ind []) (lev 0 I.1) = ind [] I.1 := by
  unfold condLev
  have hmem : ∀ J : Finset (List α), lev 0 J = lev 0 I.1 → ind [] J = ind [] I.1 := by
    intro J hJ
    have : ([] : List α) ∈ J ↔ [] ∈ I.1 := by
      have h1 : ([] : List α) ∈ lev 0 J ↔ [] ∈ J := by simp [lev]
      have h2 : ([] : List α) ∈ lev 0 I.1 ↔ [] ∈ I.1 := by simp [lev]
      rw [← h1, ← h2, hJ]
    unfold ind
    simp only [this]
  have hnum : (∑ I' : Cfg S, if lev 0 I'.1 = lev 0 I.1 then wt S lam I' * ind [] I'.1 else 0) =
      ind [] I.1 * ∑ I' : Cfg S, if lev 0 I'.1 = lev 0 I.1 then wt S lam I' else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun I' _ => ?_
    split_ifs with h
    · rw [hmem _ h]; ring
    · ring
  have hden : 0 < ∑ I' : Cfg S, if lev 0 I'.1 = lev 0 I.1 then wt S lam I' else 0 := by
    have hnn : ∀ I' ∈ (univ : Finset (Cfg S)),
        0 ≤ (if lev 0 I'.1 = lev 0 I.1 then wt S lam I' else 0) := fun I' _ => by
      split_ifs
      · exact (h1_root_wt_pos hlam I').le
      · exact le_rfl
    have := single_le_sum hnn (mem_univ I)
    rw [if_pos rfl] at this
    linarith [h1_root_wt_pos hlam I]
  rw [hnum, mul_div_assoc, div_self hden.ne', mul_one]

lemma h1_root_condLev_top (S : Finset (List α)) (lam : List α → ℝ) (N : ℕ)
    (hN : ∀ z ∈ S, z.length < N) (I : Cfg S) :
    condLev S lam N (ind []) (lev N I.1) = marg S lam [] := by
  have h0 : ∀ J : Cfg S, lev N J.1 = ∅ := fun J => by
    unfold lev
    rw [filter_eq_empty_iff]
    intro x hx
    exact ne_of_lt (hN x (h1_root_cfg_sub J hx))
  have h1 : ∀ I' : Cfg S, lev N I'.1 = lev N I.1 := fun I' => by rw [h0, h0]
  unfold condLev marg hcE hcZ
  rw [sum_congr rfl fun I' _ => if_pos (h1 I'), sum_congr rfl fun I' _ => if_pos (h1 I')]

/-- The first sums of (H9), summed over the shells, are the direct coefficients. -/
lemma h1_root_first (S : Finset (List α)) (lam : List α → ℝ)
    (A : ℕ → Finset (List α) → List α → Finset (List α) → ℝ) (N : ℕ)
    (hN : ∀ z ∈ S, z.length < N) (I : Cfg S) :
    ∑ l ∈ range N, ∑ s ∈ level S l, A l (lev (l + 1) I.1) s ((lev l I.1).erase s) * hD lam s I.1 =
      ∑ z ∈ S, h1_root_dir S A z (I.1.erase z) * hD lam z I.1 := by
  have hlev : ∀ l, level S l = S.filter (fun z => z.length = l) := fun l => rfl
  simp_rw [hlev]
  rw [← sum_fiberwise_of_maps_to (s := S) (t := range N) (g := List.length)
    (fun z hz => mem_range.2 (hN z hz))]
  refine sum_congr rfl fun l _ => sum_congr rfl fun s hs => ?_
  have hsl : s.length = l := (mem_filter.1 hs).2
  have hs' : s ∈ level S l := hs
  unfold h1_root_dir
  rw [hsl, h1_root_lev_erase_ne (by omega : s.length ≠ l + 1), h1_root_lev_erase]
  split_ifs with h
  · rfl
  · rw [h1_root_hD_trunc1 lam S I hs' h]; ring

/-- The second sums of (H9) (the ancestor differences), expanded down to single sites. -/
lemma h1_root_second (S : Finset (List α)) (lam : List α → ℝ)
    (A : ℕ → Finset (List α) → List α → Finset (List α) → ℝ)
    (W : ℕ → Finset (List α) → List α → List α → Finset (List α) → ℝ)
    (hlam : ∀ v ∈ S, 0 < lam v)
    (hstep : ∀ (l : ℕ) (β : Finset (List α)) (u : List α), u ≠ [] →
      marg (truncPin S l β) lam u =
        occMsg (truncPin S l β) lam u * (1 - marg (truncPin S l β) lam u.dropLast))
    (hinn : ∀ (l : ℕ) (β : Finset (List α)) (v : List α) (J : Cfg (truncPin S l β)),
      Ysh (truncPin S l β) lam v J.1 = ∑ z ∈ subtree (truncPin S l β) v,
        (1 - parInd v J.1) * W l β v (z.drop v.length) (h1_root_sh v (J.1.erase z)) *
          hD lam z J.1)
    (l : ℕ) (I : Cfg S) :
    ∑ s ∈ level S l, A l (lev (l + 1) I.1) s ((lev l I.1).erase s) *
        occMsg (trunc1 S l (lev (l + 1) I.1)) lam s *
          (parInd s I.1 - condLev S lam l (parInd s) (lev l I.1)) =
      ∑ z ∈ S, (∑ a ∈ range (z.length + 1), h1_root_Y S lam A W l a z (I.1.erase z)) *
        hD lam z I.1 := by
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hL : ∀ s ∈ level S 0, parInd s I.1 - condLev S lam 0 (parInd s) (lev 0 I.1) = 0 := by
      intro s hs
      have hs0 : s = [] := List.eq_nil_of_length_eq_zero (mem_filter.1 hs).2
      subst hs0
      have hp : parInd ([] : List α) = fun _ => 0 := by funext J; simp [parInd]
      rw [hp]
      simp [condLev]
    have hR : ∀ z ∈ S, ∀ a, h1_root_Y S lam A W 0 a z (I.1.erase z) = 0 := by
      intro z _ a
      unfold h1_root_Y
      rw [if_neg]
      intro h
      exact absurd (h1_root_mem_truncPin.1 h).1.2 (Nat.not_lt_zero _)
    rw [sum_eq_zero fun s hs => by rw [hL s hs, mul_zero],
      sum_eq_zero fun z hz => by rw [sum_eq_zero fun a _ => hR z hz a, zero_mul]]
  · set β := lev l I.1 with hβ
    set β' := lev (l + 1) I.1 with hβ'
    set T := truncPin S l β with hT
    set U : Cfg T := ⟨I.1.filter (fun γ => γ.length < l), h1_root_up_mem S I l⟩ with hU
    have hTl : ∀ z ∈ T, z.length < l := fun z hz => (h1_root_mem_truncPin.1 hz).1.2
    -- (a) Markov at the level and the ancestor expansion
    have ha : ∀ s ∈ level S l, parInd s I.1 - condLev S lam l (parInd s) β =
        ∑ a ∈ range l, h1_root_pi T lam s.dropLast a * Ysh T lam (s.take a) U.1 := by
      intro s hs
      have hsl : s.length = l := (mem_filter.1 hs).2
      have hs0 : s ≠ [] := by
        intro h
        rw [h] at hsl
        simp at hsl
        omega
      have hdl : s.dropLast.length = l - 1 := by rw [List.length_dropLast, hsl]
      have hpf : parInd s = fun J => ind s.dropLast (J.filter (fun γ => γ.length < l)) := by
        funext J
        unfold parInd ind
        have : s.dropLast ∈ J.filter (fun γ => γ.length < l) ↔ s.dropLast ∈ J :=
          ⟨fun h => (mem_filter.1 h).1, fun h => mem_filter.2 ⟨h, by omega⟩⟩
        simp only [this, ne_eq, hs0, not_false_eq_true, true_and]
      rw [hpf, hβ, h1_root_level_markov S lam hlam l I (ind s.dropLast), ← hβ, ← hT]
      have e := h1_root_anc_expand T lam (hstep l β) U.1 s.dropLast
      change ind s.dropLast U.1 - marg T lam s.dropLast = _
      rw [e, hdl, Nat.sub_add_cancel hlpos]
      refine sum_congr rfl fun a ha => ?_
      have hal : a ≤ l - 1 := by have := mem_range.1 ha; omega
      rw [List.dropLast_eq_take, List.take_take, hsl, min_eq_left hal]
    -- (b) the innovation expansion
    have hb : ∀ s ∈ level S l, ∀ a ∈ range l, Ysh T lam (s.take a) U.1 =
        ∑ z ∈ T.filter (fun z => s.take a <+: z), (1 - parInd (s.take a) U.1) *
          W l β (s.take a) (z.drop a) (h1_root_sh (s.take a) (U.1.erase z)) * hD lam z U.1 := by
      intro s hs a ha
      have hsa : (s.take a).length = a := by
        rw [List.length_take, (mem_filter.1 hs).2]
        exact min_eq_left (le_of_lt (mem_range.1 ha))
      rw [hinn l β (s.take a) U, hsa]
      rfl
    -- (c) assemble the triple sum and rearrange
    set F : List α → ℕ → List α → ℝ := fun s a z =>
      A l β' s (β.erase s) * occMsg (trunc1 S l β') lam s * h1_root_pi T lam s.dropLast a *
        ((1 - parInd (s.take a) U.1) *
          W l β (s.take a) (z.drop a) (h1_root_sh (s.take a) (U.1.erase z)) * hD lam z U.1)
      with hF
    have hLHS : ∑ s ∈ level S l, A l β' s (β.erase s) * occMsg (trunc1 S l β') lam s *
        (parInd s I.1 - condLev S lam l (parInd s) β) =
        ∑ s ∈ level S l, ∑ a ∈ range l, ∑ z ∈ T.filter (fun z => s.take a <+: z), F s a z := by
      refine sum_congr rfl fun s hs => ?_
      rw [ha s hs, mul_sum]
      refine sum_congr rfl fun a ha' => ?_
      rw [hb s hs a ha', mul_sum, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [hF]
      ring
    rw [hLHS, h1_root_rearrange (level S l) T l (fun s hs => (mem_filter.1 hs).2) hTl F]
    -- (d) identify the coefficients
    symm
    rw [← sum_subset (h1_root_truncPin_sub S l β) (fun z _ hz => by
      rw [sum_eq_zero fun a _ => ?_, zero_mul]
      unfold h1_root_Y
      rw [if_neg]
      intro h
      apply hz
      have hzl : z.length < l := (h1_root_mem_truncPin.1 h).1.2
      rwa [h1_root_lev_erase_ne (by omega : z.length ≠ l)] at h)]
    refine sum_congr rfl fun z hz => ?_
    have hzl : z.length < l := hTl z hz
    rw [sum_mul]
    refine sum_congr rfl fun a ha => ?_
    have haz : a ≤ z.length := Nat.lt_succ_iff.1 (mem_range.1 ha)
    have hza : (z.take a).length = a := by rw [List.length_take]; exact min_eq_left haz
    have e1 : lev l (I.1.erase z) = β := h1_root_lev_erase_ne (by omega) I.1
    have e2 : lev (l + 1) (I.1.erase z) = β' := h1_root_lev_erase_ne (by omega) I.1
    have e3 : parInd (z.take a) (I.1.erase z) = parInd (z.take a) U.1 := by
      apply h1_root_parInd_eq
      intro hx
      have hlen : (z.take a).dropLast.length < z.length := by
        rw [List.length_dropLast, hza]
        have : 0 < a := by
          rcases Nat.eq_zero_or_pos a with h | h
          · exact absurd (by rw [h]; simp) hx
          · exact h
        omega
      constructor
      · intro h
        exact mem_filter.2 ⟨(mem_erase.1 h).2, by omega⟩
      · intro h
        exact mem_erase.2 ⟨fun h' => by rw [h'] at hlen; omega, (mem_filter.1 h).1⟩
    have e4 : (I.1.erase z).filter (fun γ => γ.length < l) = U.1.erase z := filter_erase _ _ _
    have e5 : hD lam z I.1 = hD lam z U.1 := (h1_root_hD_trunc lam S I hz).symm
    have hzT : z ∈ truncPin S l (lev l (I.1.erase z)) := by rw [e1]; exact hz
    unfold h1_root_Y
    rw [if_pos hzT, e1, e2, e3, e4, e5]
    unfold h1_root_G
    rw [hza, mul_sum, sum_mul]
    refine sum_congr rfl fun s hs => ?_
    have hsz : s.take a = z.take a := (mem_filter.1 hs).2
    rw [hF]
    simp only []
    rw [hsz]
    ring

/-- **The identity of (H1)** for the coefficient family `h1_root_c`, from (H9) at every shell, the
one-step identity and the innovation expansions. -/
theorem h1_root_identity (S : Finset (List α)) (lam : List α → ℝ)
    (A : ℕ → Finset (List α) → List α → Finset (List α) → ℝ)
    (W : ℕ → Finset (List α) → List α → List α → Finset (List α) → ℝ)
    (hlam : ∀ v ∈ S, 0 < lam v)
    (h9l : ∀ (l : ℕ) (I : Cfg S),
      condLev S lam l (ind []) (lev l I.1) - condLev S lam (l + 1) (ind []) (lev (l + 1) I.1) =
        ∑ s ∈ level S l, A l (lev (l + 1) I.1) s ((lev l I.1).erase s) * hD lam s I.1 -
        ∑ s ∈ level S l, A l (lev (l + 1) I.1) s ((lev l I.1).erase s) *
          occMsg (trunc1 S l (lev (l + 1) I.1)) lam s *
            (parInd s I.1 - condLev S lam l (parInd s) (lev l I.1)))
    (hstep : ∀ (l : ℕ) (β : Finset (List α)) (u : List α), u ≠ [] →
      marg (truncPin S l β) lam u =
        occMsg (truncPin S l β) lam u * (1 - marg (truncPin S l β) lam u.dropLast))
    (hinn : ∀ (l : ℕ) (β : Finset (List α)) (v : List α) (J : Cfg (truncPin S l β)),
      Ysh (truncPin S l β) lam v J.1 = ∑ z ∈ subtree (truncPin S l β) v,
        (1 - parInd v J.1) * W l β v (z.drop v.length) (h1_root_sh v (J.1.erase z)) *
          hD lam z J.1)
    (N : ℕ) (hN : ∀ z ∈ S, z.length < N) (I : Cfg S) :
    ind [] I.1 - marg S lam [] =
      ∑ z ∈ S, h1_root_c S lam A W N z (I.1.erase z) * hD lam z I.1 := by
  rw [← h1_root_condLev_zero S lam hlam I, ← h1_root_condLev_top S lam N hN I]
  have htel := sum_range_sub' (fun l => condLev S lam l (ind []) (lev l I.1)) N
  rw [← htel, sum_congr rfl fun l _ => h9l l I, sum_sub_distrib, h1_root_first S lam A N hN I,
    sum_congr rfl fun l _ => h1_root_second S lam A W hlam hstep hinn l I, sum_comm,
    ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold h1_root_c
  rw [sub_mul, ← sum_mul]

end Family

/-! ### Real-number lemmas: Hölder, powers, geometric sums -/

section Real

/-- `d^{-m}|d^m x|^b = (d^{b-1})^m |x|^b`. -/
lemma h1_root_conv {dd : ℝ} (hd : 0 < dd) (b : ℝ) (m : ℕ) (x : ℝ) :
    (dd⁻¹) ^ m * |dd ^ m * x| ^ b = (dd ^ (b - 1)) ^ m * |x| ^ b := by
  rw [abs_mul, abs_of_pos (pow_pos hd m), Real.mul_rpow (pow_nonneg hd.le m) (abs_nonneg x),
    ← Real.rpow_pow_comm hd.le b m, ← mul_assoc, ← mul_pow, Real.rpow_sub_one hd.ne',
    div_eq_inv_mul]

/-- Hölder with weights: `(Σ wf)^b ≤ (Σ w)^{b-1} Σ w f^b`. -/
lemma h1_root_holder {ι : Type*} (s : Finset ι) {b : ℝ} (hb : 1 ≤ b) (w f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s, w i * f i) ^ b ≤ (∑ i ∈ s, w i) ^ (b - 1) * ∑ i ∈ s, w i * f i ^ b := by
  have hb0 : 0 < b := by linarith
  have h := Real.inner_le_weight_mul_Lp_of_nonneg s hb w f hw hf
  have hS0 : 0 ≤ ∑ i ∈ s, w i := sum_nonneg fun i _ => hw i
  have hM0 : 0 ≤ ∑ i ∈ s, w i * f i ^ b :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hf i) _)
  have hL0 : 0 ≤ ∑ i ∈ s, w i * f i := sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)
  calc (∑ i ∈ s, w i * f i) ^ b
      ≤ ((∑ i ∈ s, w i) ^ (1 - b⁻¹) * (∑ i ∈ s, w i * f i ^ b) ^ b⁻¹) ^ b :=
        Real.rpow_le_rpow hL0 h hb0.le
    _ = (∑ i ∈ s, w i) ^ (b - 1) * ∑ i ∈ s, w i * f i ^ b := by
        rw [Real.mul_rpow (Real.rpow_nonneg hS0 _) (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hS0,
          Real.rpow_inv_rpow hM0 hb0.ne']
        congr 2
        rw [sub_mul, inv_mul_cancel₀ hb0.ne', one_mul]

/-- Hölder in the form `(Σ x)^b ≤ (Σ w)^{b-1} Σ x^b / w^{b-1}` (positive weights). -/
lemma h1_root_holder_w {ι : Type*} (s : Finset ι) {b : ℝ} (hb : 1 ≤ b) (w x : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i) :
    (∑ i ∈ s, x i) ^ b ≤ (∑ i ∈ s, w i) ^ (b - 1) * ∑ i ∈ s, x i ^ b / w i ^ (b - 1) := by
  have h := h1_root_holder s hb w (fun i => x i / w i) (fun i => (hw i).le)
    (fun i => div_nonneg (hx i) (hw i).le)
  have e1 : ∀ i, w i * (x i / w i) = x i := fun i => mul_div_cancel₀ _ (hw i).ne'
  have e2 : ∀ i, w i * (x i / w i) ^ b = x i ^ b / w i ^ (b - 1) := fun i => by
    have hwb : 0 < w i ^ b := Real.rpow_pos_of_pos (hw i) b
    rw [Real.div_rpow (hx i) (hw i).le, Real.rpow_sub_one (hw i).ne']
    field_simp
  simp only [e1, e2] at h
  exact h

/-- The power algebra of one shell: `D^a (2(dβ)^m)^{b-1} β^m X = 2^{b-1} (β^b)^m D^{a+m} X`,
`D = d^{b-1}`. -/
lemma h1_root_alg {dd : ℝ} (hd : 0 < dd) {βc b : ℝ} (hβ : 0 < βc) (m a : ℕ) (X : ℝ) :
    (dd ^ (b - 1)) ^ a * ((2 * (dd * βc) ^ m) ^ (b - 1) * (βc ^ m * X)) =
      2 ^ (b - 1) * (βc ^ b) ^ m * ((dd ^ (b - 1)) ^ (a + m) * X) := by
  rw [Real.mul_rpow (by norm_num) (pow_nonneg (mul_nonneg hd.le hβ.le) m),
    ← Real.rpow_pow_comm (mul_nonneg hd.le hβ.le), Real.mul_rpow hd.le hβ.le, mul_pow, pow_add]
  have : (βc ^ b) ^ m = (βc ^ (b - 1)) ^ m * βc ^ m := by
    rw [← mul_pow, Real.rpow_sub_one hβ.ne', div_mul_cancel₀ _ hβ.ne']
  rw [this]
  ring

/-- The geometric weight sum over shells `l > k` and ancestor depths `a ≤ k`. -/
lemma h1_root_geom {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (k N : ℕ) :
    ∑ p ∈ Ico (k + 1) N ×ˢ range (k + 1), θ ^ (p.1 - p.2) ≤ 1 / (1 - θ) ^ 2 := by
  rw [sum_product]
  have h : ∀ l ∈ Ico (k + 1) N, ∑ a ∈ range (k + 1), θ ^ (l - a) =
      θ ^ (l - (k + 1)) * ∑ a ∈ range (k + 1), θ ^ (k + 1 - a) := by
    intro l hl
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [← pow_add]
    congr 1
    have := (mem_Ico.1 hl).1
    have := mem_range.1 ha
    omega
  rw [sum_congr rfl h, ← sum_mul]
  have hg : ∀ n : ℕ, ∑ j ∈ range n, θ ^ j ≤ 1 / (1 - θ) := fun n => by
    have h := geom_sum_mul θ n
    have hpos : 0 < 1 - θ := by linarith
    rw [le_div_iff₀ hpos]
    have e : (∑ j ∈ range n, θ ^ j) * (1 - θ) = 1 - θ ^ n := by
      rw [show (1 : ℝ) - θ = -(θ - 1) by ring, mul_neg, h]
      ring
    rw [e]
    linarith [pow_nonneg h0.le n]
  have hA : ∑ a ∈ range (k + 1), θ ^ (k + 1 - a) ≤ 1 / (1 - θ) := by
    have e : ∑ a ∈ range (k + 1), θ ^ (k + 1 - a) = ∑ j ∈ range (k + 1), θ ^ (j + 1) := by
      rw [← sum_range_reflect (fun j => θ ^ (j + 1)) (k + 1)]
      refine sum_congr rfl fun a ha => ?_
      have := mem_range.1 ha
      congr 1
      omega
    rw [e]
    refine le_trans (sum_le_sum fun j _ => ?_) (hg (k + 1))
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg h0.le j) h1.le
  have hB : ∑ l ∈ Ico (k + 1) N, θ ^ (l - (k + 1)) ≤ 1 / (1 - θ) := by
    rw [sum_Ico_eq_sum_range]
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (hg _)
    congr 1
    omega
  have hpos : 0 < 1 / (1 - θ) := by
    apply div_pos one_pos
    linarith
  calc (∑ l ∈ Ico (k + 1) N, θ ^ (l - (k + 1))) * ∑ a ∈ range (k + 1), θ ^ (k + 1 - a)
      ≤ (1 / (1 - θ)) * (1 / (1 - θ)) :=
        mul_le_mul hB hA (sum_nonneg fun _ _ => pow_nonneg h0.le _) hpos.le
    _ = 1 / (1 - θ) ^ 2 := by rw [div_mul_div_comm, one_mul, sq]

end Real

/-! ### Level masses of the message route products -/

section Masses

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The product of `q` along the route from `v` to `v ++ σ` is a route product (`pathW`). -/
lemma h1_root_prod_pathW (q : List α → ℝ) (v : List α) (σ : List α) :
    ∏ t ∈ Ioc v.length (v.length + σ.length), q ((v ++ σ).take t) =
      pathW (fun x i => q (v ++ x ++ [i])) σ := by
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton σ x ih =>
    rw [List.length_append, List.length_singleton, ← add_assoc, prod_Ioc_succ_top (by omega),
      pathW_append_single, ← ih]
    congr 1
    · refine prod_congr rfl fun t ht => ?_
      rw [← List.append_assoc, List.take_append_of_le_length (by simp; exact (mem_Ioc.1 ht).2)]
    · rw [← List.append_assoc, List.take_of_length_le
        (by simp only [List.length_append, List.length_singleton]; omega)]

/-- **Level mass of the occupancy products** below a vertex `v` at depth `a`: with every factor
in `[0, β]`, vanishing off `S`, and branching `≤ d` (`≤ d+1` at the root),
`Σ_{s ⪰ v, |s| = l} ∏_{a<t≤l} q(s_t) ≤ 2 (dβ)^{l-a}`. -/
lemma h1_root_Omega {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α))
    (hcard : Fintype.card α ≤ d + 1)
    (hbr : ∀ v : List α, v ≠ [] → (univ.filter (fun i => v ++ [i] ∈ S)).card ≤ d)
    {βc : ℝ} (hβ0 : 0 ≤ βc) (q : List α → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ βc)
    (hqS : ∀ x, x ∉ S → q x = 0) (l a : ℕ) (hal : a < l) (v : List α) (hv : v.length = a) :
    ∑ s ∈ (level S l).filter (fun s => s.take a = v), ∏ t ∈ Ioc a l, q (s.take t) ≤
      2 * ((d : ℝ) * βc) ^ (l - a) := by
  set ν : List α → α → ℝ := fun x i => q (v ++ x ++ [i]) with hν
  set Fv := (level S l).filter (fun s => s.take a = v) with hFv
  have hrep : ∀ s ∈ Fv, ∏ t ∈ Ioc a l, q (s.take t) = pathW ν (s.drop a) := by
    intro s hs
    have hsl : s.length = l := (mem_filter.1 (mem_filter.1 hs).1).2
    have hsv : s.take a = v := (mem_filter.1 hs).2
    have hs_eq : v ++ s.drop a = s := by rw [← hsv, List.take_append_drop]
    have h := h1_root_prod_pathW q v (s.drop a)
    rw [hs_eq, hv, List.length_drop, hsl, Nat.add_sub_cancel' hal.le] at h
    exact h
  rw [sum_congr rfl hrep]
  have hinj : ∀ x ∈ Fv, ∀ y ∈ Fv, x.drop a = y.drop a → x = y := by
    intro x hx y hy hxy
    rw [← List.take_append_drop a x, ← List.take_append_drop a y, (mem_filter.1 hx).2,
      (mem_filter.1 hy).2, hxy]
  rw [← sum_image (f := pathW ν) hinj]
  have hlen : ∀ σ ∈ Fv.image (fun s => s.drop a), σ.length = l - a := by
    intro σ hσ
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hσ
    rw [List.length_drop, (mem_filter.1 (mem_filter.1 hs).1).2]
  have hν0 : ∀ x i, 0 ≤ ν x i := fun x i => hq0 _
  refine (sum_level_le _ (l - a) hlen (pathW ν) (fun γ => pathW_nonneg hν0 γ)).trans ?_
  set r : ℕ → ℝ := fun t => if a = 0 ∧ t = 0 then ((d : ℝ) + 1) * βc else (d : ℝ) * βc
    with hr
  have hrow : ∀ x : List α, ∑ i, ν x i ≤ r x.length := by
    intro x
    have h1 : ∑ i, ν x i = ∑ i ∈ univ.filter (fun i => v ++ x ++ [i] ∈ S), ν x i := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · exact hqS _ h
    have h2 : ∑ i ∈ univ.filter (fun i => v ++ x ++ [i] ∈ S), ν x i ≤
        ((univ.filter (fun i => v ++ x ++ [i] ∈ S)).card : ℝ) * βc := by
      have := sum_le_card_nsmul (univ.filter (fun i => v ++ x ++ [i] ∈ S)) (ν x) βc
        (fun i _ => hq1 _)
      rwa [nsmul_eq_mul] at this
    rw [h1]
    refine h2.trans ?_
    by_cases h0 : a = 0 ∧ x.length = 0
    · have hc : (univ.filter (fun i => v ++ x ++ [i] ∈ S)).card ≤ d + 1 :=
        (card_le_univ _).trans hcard
      rw [hr]
      simp only [h0, and_self, if_true]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hβ0
    · have hne : v ++ x ≠ [] := by
        intro h
        apply h0
        rw [List.append_eq_nil_iff] at h
        rw [h.1] at hv
        exact ⟨hv.symm, by rw [h.2]; rfl⟩
      have hc := hbr (v ++ x) hne
      rw [hr]
      simp only [h0, if_false]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hβ0
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr0 : ∀ t, 0 ≤ r t := fun t => by
    rw [hr]
    dsimp only
    split_ifs <;> positivity
  refine (levelMass_le (l - a) ν r hν0 hr0 hrow).trans ?_
  obtain ⟨m, hm⟩ : ∃ m, l - a = m + 1 := ⟨l - a - 1, by omega⟩
  rw [hm, prod_range_succ']
  have hrest : ∏ t ∈ range m, r (t + 1) = ((d : ℝ) * βc) ^ m := by
    rw [prod_congr rfl fun t _ => (show r (t + 1) = (d : ℝ) * βc by rw [hr]; simp)]
    rw [prod_const, card_range]
  rw [hrest, pow_succ]
  have hr0' : r 0 ≤ 2 * ((d : ℝ) * βc) := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [hr]
    dsimp only
    split_ifs
    · nlinarith
    · nlinarith
  calc ((d : ℝ) * βc) ^ m * r 0 ≤ ((d : ℝ) * βc) ^ m * (2 * ((d : ℝ) * βc)) :=
        mul_le_mul_of_nonneg_left hr0' (pow_nonneg (mul_nonneg hd0 hβ0) m)
    _ = 2 * (((d : ℝ) * βc) ^ m * ((d : ℝ) * βc)) := by ring

lemma h1_root_pi_abs (T : Finset (List α)) (lam : List α → ℝ)
    (hT0 : ∀ x, 0 ≤ occMsg T lam x) (s : List α) (a : ℕ) :
    |h1_root_pi T lam s a| = ∏ t ∈ Ioc a s.length, occMsg T lam (s.take t) := by
  unfold h1_root_pi
  rw [abs_prod]
  exact prod_congr rfl fun t _ => by rw [abs_neg, abs_of_nonneg (hT0 _)]

/-- `|p_s · π(s.dropLast, a)| = ∏_{a<t≤l} q(s_t)` with the occupancies `q` of `truncPin` above
the level and of `trunc1` on it. -/
lemma h1_root_omega_eq (T R : Finset (List α)) (lam : List α → ℝ)
    (hT0 : ∀ x, 0 ≤ occMsg T lam x) (hR0 : ∀ x, 0 ≤ occMsg R lam x) {l a : ℕ} (hal : a < l)
    {s : List α} (hsl : s.length = l) :
    |occMsg R lam s * h1_root_pi T lam s.dropLast a| =
      ∏ t ∈ Ioc a l, (if (s.take t).length < l then occMsg T lam (s.take t)
        else occMsg R lam (s.take t)) := by
  rw [abs_mul, abs_of_nonneg (hR0 s), h1_root_pi_abs T lam hT0, List.length_dropLast, hsl]
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel, prod_Ioc_succ_top (by omega : a ≤ m),
    List.take_of_length_le (by omega : s.length ≤ m + 1), if_neg (by omega), mul_comm]
  congr 1
  refine prod_congr rfl fun t ht => ?_
  have htm := (mem_Ioc.1 ht).2
  rw [if_pos (by rw [List.length_take]; omega), List.dropLast_eq_take, List.take_take, hsl,
    Nat.add_sub_cancel, min_eq_left htm]

end Masses

/-! ### The bounds -/

section Bounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The `ℓ^b` mass of the ancestor coefficients at depth `a` of shell `l` (heat.md §3: "At depth
`a<l` the modulus of a coefficient is at most `β^{l−a}` times the sum of `|a_s|` over its level-`l`
descendants. These coefficients have `ℓ^b` norm at most `Cβ^{l−a}d^{−(1−1/b)a}` by (H2) and
Hölder"). -/
lemma h1_root_Gsum {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (A : ℕ → Finset (List α) → List α → Finset (List α) → ℝ)
    (hcard : Fintype.card α ≤ d + 1)
    (hbr : ∀ v : List α, v ≠ [] → (univ.filter (fun i => v ++ [i] ∈ S)).card ≤ d)
    {βc : ℝ} (hβ0 : 0 ≤ βc)
    (hocc : ∀ X ⊆ S, ∀ u, 0 ≤ occMsg X lam u ∧ occMsg X lam u ≤ βc)
    {b : ℝ} (hb : 1 ≤ b) (l a : ℕ) (hal : a < l) (β β' : Finset (List α))
    (V : Finset (List α)) (hV : ∀ v ∈ V, v.length = a) :
    ∑ v ∈ V, |h1_root_G S lam A l β β' v| ^ b ≤
      (2 * ((d : ℝ) * βc) ^ (l - a)) ^ (b - 1) *
        (βc ^ (l - a) * ∑ s ∈ level (trunc1 S l β') l, |A l β' s (β.erase s)| ^ b) := by
  set T := truncPin S l β with hT
  set R := trunc1 S l β' with hR
  have hTS : T ⊆ S := h1_root_truncPin_sub S l β
  have hRS : R ⊆ S := h1_root_trunc1_sub S l β'
  set q : List α → ℝ := fun x => if x.length < l then occMsg T lam x else occMsg R lam x
    with hq
  have hq0 : ∀ x, 0 ≤ q x := fun x => by
    rw [hq]
    dsimp only
    split_ifs
    · exact (hocc T hTS x).1
    · exact (hocc R hRS x).1
  have hq1 : ∀ x, q x ≤ βc := fun x => by
    rw [hq]
    dsimp only
    split_ifs
    · exact (hocc T hTS x).2
    · exact (hocc R hRS x).2
  have hqS : ∀ x, x ∉ S → q x = 0 := fun x hx => by
    rw [hq]
    dsimp only
    split_ifs
    · exact h1_root_occMsg_not_mem T lam (fun h => hx (hTS h))
    · exact h1_root_occMsg_not_mem R lam (fun h => hx (hRS h))
  set ω : List α → ℝ := fun s => ∏ t ∈ Ioc a l, q (s.take t) with hω
  have hω0 : ∀ s, 0 ≤ ω s := fun s => prod_nonneg fun t _ => hq0 _
  have hω1 : ∀ s, ω s ≤ βc ^ (l - a) := fun s => by
    calc ω s ≤ ∏ t ∈ Ioc a l, βc := prod_le_prod₀ (fun t _ => hq0 _) (fun t _ => hq1 _)
      _ = βc ^ (l - a) := by rw [prod_const, Nat.card_Ioc]
  have hωR : ∀ s ∈ level S l, s ∉ R → ω s = 0 := by
    intro s hs hsR
    have hsl := (mem_filter.1 hs).2
    apply prod_eq_zero (i := l) (mem_Ioc.2 ⟨hal, le_rfl⟩)
    rw [hq]
    dsimp only
    rw [List.take_of_length_le (le_of_eq hsl), hsl, if_neg (lt_irrefl l)]
    exact h1_root_occMsg_not_mem R lam hsR
  set Aa : List α → ℝ := fun s => |A l β' s (β.erase s)| with hAa
  have hGω : ∀ v ∈ V, |h1_root_G S lam A l β β' v| ≤
      ∑ s ∈ (level S l).filter (fun s => s.take a = v), ω s * Aa s := by
    intro v hv
    unfold h1_root_G
    rw [hV v hv]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun s hs => ?_))
    have hsl := (mem_filter.1 (mem_filter.1 hs).1).2
    rw [mul_assoc, abs_mul, ← hR, ← hT,
      h1_root_omega_eq T R lam (fun x => (hocc T hTS x).1) (fun x => (hocc R hRS x).1) hal hsl,
      hAa, mul_comm]
  have hΩ : ∀ v ∈ V, ∑ s ∈ (level S l).filter (fun s => s.take a = v), ω s ≤
      2 * ((d : ℝ) * βc) ^ (l - a) :=
    fun v hv => h1_root_Omega hd S hcard hbr hβ0 q hq0 hq1 hqS l a hal v (hV v hv)
  have hb1 : 0 ≤ b - 1 := by linarith
  have hpt : ∀ v ∈ V, |h1_root_G S lam A l β β' v| ^ b ≤
      (2 * ((d : ℝ) * βc) ^ (l - a)) ^ (b - 1) *
        ∑ s ∈ (level S l).filter (fun s => s.take a = v), ω s * Aa s ^ b := by
    intro v hv
    calc |h1_root_G S lam A l β β' v| ^ b
        ≤ (∑ s ∈ (level S l).filter (fun s => s.take a = v), ω s * Aa s) ^ b :=
          Real.rpow_le_rpow (abs_nonneg _) (hGω v hv) (by linarith)
      _ ≤ (∑ s ∈ (level S l).filter (fun s => s.take a = v), ω s) ^ (b - 1) *
            ∑ s ∈ (level S l).filter (fun s => s.take a = v), ω s * Aa s ^ b :=
          h1_root_holder _ hb ω Aa hω0 (fun s => abs_nonneg _)
      _ ≤ (2 * ((d : ℝ) * βc) ^ (l - a)) ^ (b - 1) *
            ∑ s ∈ (level S l).filter (fun s => s.take a = v), ω s * Aa s ^ b :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (sum_nonneg fun s _ => hω0 s) (hΩ v hv) hb1)
            (sum_nonneg fun s _ => mul_nonneg (hω0 s) (Real.rpow_nonneg (abs_nonneg _) _))
  have hK0 : 0 ≤ (2 * ((d : ℝ) * βc) ^ (l - a)) ^ (b - 1) :=
    Real.rpow_nonneg (by positivity) _
  calc ∑ v ∈ V, |h1_root_G S lam A l β β' v| ^ b
      ≤ ∑ v ∈ V, (2 * ((d : ℝ) * βc) ^ (l - a)) ^ (b - 1) *
          ∑ s ∈ (level S l).filter (fun s => s.take a = v), ω s * Aa s ^ b := sum_le_sum hpt
    _ = (2 * ((d : ℝ) * βc) ^ (l - a)) ^ (b - 1) *
          ∑ s ∈ (level S l).filter (fun s => s.take a ∈ V), ω s * Aa s ^ b := by
        rw [← mul_sum, sum_fiberwise_eq_sum_filter]
    _ ≤ (2 * ((d : ℝ) * βc) ^ (l - a)) ^ (b - 1) * ∑ s ∈ level S l, ω s * Aa s ^ b :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun s _ _ => mul_nonneg (hω0 s) (Real.rpow_nonneg (abs_nonneg _) _))) hK0
    _ ≤ (2 * ((d : ℝ) * βc) ^ (l - a)) ^ (b - 1) *
          (βc ^ (l - a) * ∑ s ∈ level R l, Aa s ^ b) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        rw [mul_sum]
        have hlevR : level R l = (level S l).filter (fun s => s ∈ R) := by
          ext s
          simp only [level, mem_filter]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨hRS h1, h2⟩, h1⟩
          · rintro ⟨⟨_, h2⟩, h3⟩
            exact ⟨h3, h2⟩
        rw [hlevR, sum_filter]
        refine sum_le_sum fun s hs => ?_
        split_ifs with h
        · exact mul_le_mul_of_nonneg_right (hω1 s) (Real.rpow_nonneg (abs_nonneg _) _)
        · rw [hωR s hs h, zero_mul]

/-- **One shell, one ancestor depth** (heat.md §3: "Use the weaker block estimate on each
innovation below its own vertex with boundary `B_l` fixed. Thus for a tested level `k`, `a≤k<l`, the
cost in `ℓ^b` norm is at most `C_εd^{−(1−1/b)k}β^{l−a}d^{ε(k−a)}`"). -/
lemma h1_root_Ybound {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (A : ℕ → Finset (List α) → List α → Finset (List α) → ℝ)
    (W : ℕ → Finset (List α) → List α → List α → Finset (List α) → ℝ)
    (hcard : Fintype.card α ≤ d + 1)
    (hbr : ∀ v : List α, v ≠ [] → (univ.filter (fun i => v ++ [i] ∈ S)).card ≤ d)
    {βc : ℝ} (hβ0 : 0 ≤ βc)
    (hocc : ∀ X ⊆ S, ∀ u, 0 ≤ occMsg X lam u ∧ occMsg X lam u ≤ βc)
    {b : ℝ} (hb : 1 ≤ b) {Dd Cw E : ℝ} (hDd : 0 ≤ Dd) (hCw : 0 ≤ Cw) (hE0 : 0 ≤ E)
    (hWbd : ∀ (l : ℕ) (β : Finset (List α)) (v : List α) (I' : Cfg (shiftS (truncPin S l β) v))
      (m : ℕ), ∑ z' ∈ level (shiftS (truncPin S l β) v) m,
        Dd ^ m * |W l β v z' (I'.1.erase z')| ^ b ≤ Cw * E ^ m)
    (I : Cfg S) (k l a : ℕ) (hkl : k < l) (hak : a ≤ k) :
    ∑ z ∈ level S k, Dd ^ k * |h1_root_Y S lam A W l a z (I.1.erase z)| ^ b ≤
      Cw * E ^ (k - a) * (Dd ^ a * ((2 * ((d : ℝ) * βc) ^ (l - a)) ^ (b - 1) *
        (βc ^ (l - a) * ∑ s ∈ level (trunc1 S l (lev (l + 1) I.1)) l,
          |A l (lev (l + 1) I.1) s ((lev l I.1).erase s)| ^ b))) := by
  have hb0 : 0 < b := by linarith
  have hUmem := h1_root_up_mem S I l
  have hpt : ∀ z ∈ level S k, Dd ^ k * |h1_root_Y S lam A W l a z (I.1.erase z)| ^ b ≤
      if z ∈ truncPin S l (lev l I.1) then
        Dd ^ k * (|W l (lev l I.1) (z.take a) (z.drop a)
          (h1_root_sh (z.take a) ((I.1.filter (fun γ => γ.length < l)).erase z))| ^ b *
          |h1_root_G S lam A l (lev l I.1) (lev (l + 1) I.1) (z.take a)| ^ b)
      else 0 := by
    intro z hz
    have hzk : z.length = k := (mem_filter.1 hz).2
    have e1 : lev l (I.1.erase z) = lev l I.1 := h1_root_lev_erase_ne (by omega) I.1
    have e2 : lev (l + 1) (I.1.erase z) = lev (l + 1) I.1 := h1_root_lev_erase_ne (by omega) I.1
    have e4 : (I.1.erase z).filter (fun γ => γ.length < l) =
        (I.1.filter (fun γ => γ.length < l)).erase z := filter_erase _ _ _
    unfold h1_root_Y
    rw [e1, e2, e4]
    by_cases hzT : z ∈ truncPin S l (lev l I.1)
    · rw [if_pos hzT, if_pos hzT]
      have hp : |1 - parInd (z.take a) (I.1.erase z)| ≤ 1 := by
        unfold parInd
        split_ifs <;> norm_num
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hDd k)
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      apply Real.rpow_le_rpow (abs_nonneg _) _ hb0.le
      rw [abs_mul, abs_mul]
      have h1 := abs_nonneg (W l (lev l I.1) (z.take a) (z.drop a)
          (h1_root_sh (z.take a) ((I.1.filter (fun γ => γ.length < l)).erase z)))
      have h2 := abs_nonneg (h1_root_G S lam A l (lev l I.1) (lev (l + 1) I.1) (z.take a))
      calc |1 - parInd (z.take a) (I.1.erase z)| *
            |W l (lev l I.1) (z.take a) (z.drop a)
              (h1_root_sh (z.take a) ((I.1.filter (fun γ => γ.length < l)).erase z))| *
            |h1_root_G S lam A l (lev l I.1) (lev (l + 1) I.1) (z.take a)|
          ≤ 1 * |W l (lev l I.1) (z.take a) (z.drop a)
              (h1_root_sh (z.take a) ((I.1.filter (fun γ => γ.length < l)).erase z))| *
            |h1_root_G S lam A l (lev l I.1) (lev (l + 1) I.1) (z.take a)| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp h1) h2
        _ = _ := by ring
    · rw [if_neg hzT, if_neg hzT, abs_zero, Real.zero_rpow hb0.ne', mul_zero]
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_filter]
  set Z := (level S k).filter (fun z => z ∈ truncPin S l (lev l I.1)) with hZ
  rw [← sum_fiberwise_of_maps_to (s := Z) (t := Z.image (fun z => z.take a))
    (g := fun z => z.take a) (fun z hz => mem_image_of_mem _ hz)]
  have hV : ∀ v ∈ Z.image (fun z => z.take a), v.length = a := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
    rw [List.length_take, (mem_filter.1 (mem_filter.1 hz).1).2]
    exact min_eq_left hak
  set U : Cfg (truncPin S l (lev l I.1)) := ⟨I.1.filter (fun γ => γ.length < l), hUmem⟩ with hU
  have hinner : ∀ v ∈ Z.image (fun z => z.take a),
      ∑ z ∈ Z.filter (fun z => z.take a = v),
        Dd ^ k * (|W l (lev l I.1) (z.take a) (z.drop a)
          (h1_root_sh (z.take a) ((I.1.filter (fun γ => γ.length < l)).erase z))| ^ b *
          |h1_root_G S lam A l (lev l I.1) (lev (l + 1) I.1) (z.take a)| ^ b) ≤
      Dd ^ a * |h1_root_G S lam A l (lev l I.1) (lev (l + 1) I.1) v| ^ b * (Cw * E ^ (k - a)) := by
    intro v hv
    have hva := hV v hv
    have hfz : ∀ z ∈ Z.filter (fun z => z.take a = v),
        Dd ^ k * (|W l (lev l I.1) (z.take a) (z.drop a)
          (h1_root_sh (z.take a) ((I.1.filter (fun γ => γ.length < l)).erase z))| ^ b *
          |h1_root_G S lam A l (lev l I.1) (lev (l + 1) I.1) (z.take a)| ^ b) =
        Dd ^ a * |h1_root_G S lam A l (lev l I.1) (lev (l + 1) I.1) v| ^ b *
          (Dd ^ (k - a) * |W l (lev l I.1) v (z.drop a) ((h1_root_sh v U.1).erase (z.drop a))| ^ b) := by
      intro z hz
      have hzv := (mem_filter.1 hz).2
      have hzk : z.length = k := (mem_filter.1 (mem_filter.1 (mem_filter.1 hz).1).1).2
      have hvz : v <+: z := by rw [← hzv]; exact List.take_prefix a z
      rw [hzv, h1_root_sh_erase v _ hvz, hva]
      rw [show Dd ^ k = Dd ^ a * Dd ^ (k - a) by rw [← pow_add, Nat.add_sub_cancel' hak]]
      ring
    rw [sum_congr rfl hfz, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hDd a) (Real.rpow_nonneg
      (abs_nonneg _) _))
    have hinj : ∀ x ∈ Z.filter (fun z => z.take a = v), ∀ y ∈ Z.filter (fun z => z.take a = v),
        x.drop a = y.drop a → x = y := by
      intro x hx y hy hxy
      rw [← List.take_append_drop a x, ← List.take_append_drop a y, (mem_filter.1 hx).2,
        (mem_filter.1 hy).2, hxy]
    rw [← sum_image (f := fun z' => Dd ^ (k - a) *
      |W l (lev l I.1) v z' ((h1_root_sh v U.1).erase z')| ^ b) hinj]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
      (hWbd l (lev l I.1) v ⟨h1_root_sh v U.1, h1_root_sh_mem _ v U⟩ (k - a))
    · intro z' hz'
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hz'
      have hzv := (mem_filter.1 hz).2
      have hzT := (mem_filter.1 (mem_filter.1 hz).1).2
      have hzk : z.length = k := (mem_filter.1 (mem_filter.1 (mem_filter.1 hz).1).1).2
      have hvz : v <+: z := by rw [← hzv]; exact List.take_prefix a z
      refine mem_filter.2 ⟨?_, by rw [List.length_drop, hzk]⟩
      unfold shiftS
      refine mem_image.2 ⟨z, mem_filter.2 ⟨hzT, hvz⟩, by rw [hva]⟩
    · intro _ _ _
      exact mul_nonneg (pow_nonneg hDd _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hE0' : 0 ≤ Cw * E ^ (k - a) := mul_nonneg hCw (pow_nonneg hE0 _)
  refine (sum_le_sum hinner).trans ?_
  calc ∑ v ∈ Z.image (fun z => z.take a),
        Dd ^ a * |h1_root_G S lam A l (lev l I.1) (lev (l + 1) I.1) v| ^ b * (Cw * E ^ (k - a))
      = Cw * E ^ (k - a) * (Dd ^ a * ∑ v ∈ Z.image (fun z => z.take a),
          |h1_root_G S lam A l (lev l I.1) (lev (l + 1) I.1) v| ^ b) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun v _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h1_root_Gsum hd S lam A hcard hbr hβ0 hocc hb l a (by omega) (lev l I.1)
          (lev (l + 1) I.1) _ hV) (pow_nonneg hDd a)) hE0'

/-- The direct terms: the loss-free (H2) level bound of `h2u` on `trunc1` ("the direct term at
`l=k`"). -/
lemma h1_root_dirbound (S : Finset (List α))
    (A : ℕ → Finset (List α) → List α → Finset (List α) → ℝ) {b : ℝ} (hb : 1 ≤ b) {Dd C₂ : ℝ}
    (hAbd : ∀ (l : ℕ) (β' β : Finset (List α)), β ⊆ level (trunc1 S l β') l →
      ∑ s ∈ level (trunc1 S l β') l, Dd ^ l * |A l β' s (β.erase s)| ^ b ≤ C₂)
    (I : Cfg S) (k : ℕ) :
    ∑ z ∈ level S k, Dd ^ k * |h1_root_dir S A z (I.1.erase z)| ^ b ≤ C₂ := by
  have hb0 : 0 < b := by linarith
  have hRS := h1_root_trunc1_sub S k (lev (k + 1) I.1)
  have e : ∀ z ∈ level S k, Dd ^ k * |h1_root_dir S A z (I.1.erase z)| ^ b =
      if z ∈ trunc1 S k (lev (k + 1) I.1) then
        Dd ^ k * |A k (lev (k + 1) I.1) z ((lev k I.1).erase z)| ^ b else 0 := by
    intro z hz
    have hzk : z.length = k := (mem_filter.1 hz).2
    unfold h1_root_dir
    rw [hzk, h1_root_lev_erase_ne (by omega : z.length ≠ k + 1), h1_root_lev_erase]
    split_ifs
    · rfl
    · rw [abs_zero, Real.zero_rpow hb0.ne', mul_zero]
  rw [sum_congr rfl e, ← sum_filter]
  have hlev : (level S k).filter (fun z => z ∈ trunc1 S k (lev (k + 1) I.1)) =
      level (trunc1 S k (lev (k + 1) I.1)) k := by
    ext z
    simp only [level, mem_filter]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨hRS h1, h2⟩, h1⟩
  rw [hlev]
  exact hAbd k _ _ (h1_root_lev_sub_trunc1 S I k)

lemma h1_root_wcancel {θ : ℝ} (hθ : 0 < θ) (b : ℝ) (m : ℕ) :
    1 / (θ ^ m) ^ (b - 1) * (θ ^ b) ^ m = θ ^ m := by
  rw [← Real.rpow_pow_comm hθ.le, Real.rpow_sub_one hθ.ne', div_pow, one_div_div,
    div_mul_cancel₀ _ (pow_ne_zero _ (Real.rpow_pos_of_pos hθ b).ne')]

/-- **The loss-free level bound** for the family `h1_root_c` (heat.md §3: "For `βd^ε<1`, summing
over `a≤k<l` costs a bounded factor. This and the direct term at `l=k` give (H1)"). -/
theorem h1_root_bound {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (A : ℕ → Finset (List α) → List α → Finset (List α) → ℝ)
    (W : ℕ → Finset (List α) → List α → List α → Finset (List α) → ℝ)
    (hcard : Fintype.card α ≤ d + 1)
    (hbr : ∀ v : List α, v ≠ [] → (univ.filter (fun i => v ++ [i] ∈ S)).card ≤ d)
    {βc : ℝ} (hβ0 : 0 < βc)
    (hocc : ∀ X ⊆ S, ∀ u, 0 ≤ occMsg X lam u ∧ occMsg X lam u ≤ βc)
    {b : ℝ} (hb : 1 ≤ b) {C₂ Cw E θ : ℝ} (hC₂ : 0 ≤ C₂) (hCw : 0 ≤ Cw) (hE : 1 ≤ E)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ : E * βc ^ b = θ ^ b)
    (hAbd : ∀ (l : ℕ) (β' β : Finset (List α)), β ⊆ level (trunc1 S l β') l →
      ∑ s ∈ level (trunc1 S l β') l, ((d : ℝ) ^ (b - 1)) ^ l * |A l β' s (β.erase s)| ^ b ≤ C₂)
    (hWbd : ∀ (l : ℕ) (β : Finset (List α)) (v : List α) (I' : Cfg (shiftS (truncPin S l β) v))
      (m : ℕ), ∑ z' ∈ level (shiftS (truncPin S l β) v) m,
        ((d : ℝ) ^ (b - 1)) ^ m * |W l β v z' (I'.1.erase z')| ^ b ≤ Cw * E ^ m)
    (N : ℕ) (I : Cfg S) (k : ℕ) :
    ∑ z ∈ level S k, ((d : ℝ) ^ (b - 1)) ^ k * |h1_root_c S lam A W N z (I.1.erase z)| ^ b ≤
      (1 + 1 / (1 - θ) ^ 2) ^ (b - 1) * (C₂ + Cw * C₂ * 2 ^ (b - 1) * (1 / (1 - θ) ^ 2)) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 ≤ b - 1 := by linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  set Dd := (d : ℝ) ^ (b - 1) with hDd
  have hDd0 : 0 ≤ Dd := Real.rpow_nonneg hdpos.le _
  set P := Ico (k + 1) N ×ˢ range (k + 1) with hP
  set Wt := 1 + 1 / (1 - θ) ^ 2 with hWt
  set C₃ := Cw * C₂ * 2 ^ (b - 1) with hC₃
  have hC₃0 : 0 ≤ C₃ := mul_nonneg (mul_nonneg hCw hC₂) (Real.rpow_nonneg (by norm_num) _)
  have hWt0 : 0 < Wt := by rw [hWt]; positivity
  -- one shell and one ancestor depth
  have hYp : ∀ p ∈ P, ∑ z ∈ level S k, Dd ^ k * |h1_root_Y S lam A W p.1 p.2 z (I.1.erase z)| ^ b
      ≤ C₃ * (θ ^ b) ^ (p.1 - p.2) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    have hkl : k < p.1 := by have := (mem_Ico.1 hp1).1; omega
    have hak : p.2 ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hp2)
    refine (h1_root_Ybound hd S lam A W hcard hbr hβ0.le hocc hb hDd0 hCw (by linarith) hWbd I k
      p.1 p.2 hkl hak).trans ?_
    have hm : p.2 + (p.1 - p.2) = p.1 := by omega
    rw [h1_root_alg hdpos hβ0 (p.1 - p.2) p.2, hm]
    have hA := hAbd p.1 (lev (p.1 + 1) I.1) (lev p.1 I.1) (h1_root_lev_sub_trunc1 S I p.1)
    rw [← mul_sum] at hA
    have hX0 : 0 ≤ Dd ^ p.1 * ∑ s ∈ level (trunc1 S p.1 (lev (p.1 + 1) I.1)) p.1,
        |A p.1 (lev (p.1 + 1) I.1) s ((lev p.1 I.1).erase s)| ^ b :=
      mul_nonneg (pow_nonneg hDd0 _) (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    have h2 : (0 : ℝ) ≤ 2 ^ (b - 1) := Real.rpow_nonneg (by norm_num) _
    have hβb : 0 ≤ (βc ^ b) ^ (p.1 - p.2) := pow_nonneg (Real.rpow_nonneg hβ0.le _) _
    have hEk : E ^ (k - p.2) ≤ E ^ (p.1 - p.2) := pow_le_pow_right₀ hE (by omega)
    have hE0 : 0 ≤ E ^ (k - p.2) := pow_nonneg (by linarith) _
    calc Cw * E ^ (k - p.2) * (2 ^ (b - 1) * (βc ^ b) ^ (p.1 - p.2) *
          (Dd ^ p.1 * ∑ s ∈ level (trunc1 S p.1 (lev (p.1 + 1) I.1)) p.1,
            |A p.1 (lev (p.1 + 1) I.1) s ((lev p.1 I.1).erase s)| ^ b))
        ≤ Cw * E ^ (p.1 - p.2) * (2 ^ (b - 1) * (βc ^ b) ^ (p.1 - p.2) * C₂) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hEk hCw)
            (mul_le_mul_of_nonneg_left hA (mul_nonneg h2 hβb))
            (mul_nonneg (mul_nonneg h2 hβb) hX0)
            (mul_nonneg hCw (pow_nonneg (by linarith) _))
      _ = C₃ * (E * βc ^ b) ^ (p.1 - p.2) := by rw [hC₃, mul_pow]; ring
      _ = C₃ * (θ ^ b) ^ (p.1 - p.2) := by rw [hθ]
  -- pointwise Hölder at each tested site
  have habs : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by
    rw [sub_eq_add_neg]
    exact (abs_add_le x (-y)).trans (le_of_eq (by rw [abs_neg]))
  have hcz : ∀ z ∈ level S k, |h1_root_c S lam A W N z (I.1.erase z)| ^ b ≤
      Wt ^ (b - 1) * (|h1_root_dir S A z (I.1.erase z)| ^ b + ∑ p ∈ P,
        |h1_root_Y S lam A W p.1 p.2 z (I.1.erase z)| ^ b / (θ ^ (p.1 - p.2)) ^ (b - 1)) := by
    intro z hz
    have hzk : z.length = k := (mem_filter.1 hz).2
    set x₀ := |h1_root_dir S A z (I.1.erase z)| with hx₀
    set x : ℕ × ℕ → ℝ := fun p => |h1_root_Y S lam A W p.1 p.2 z (I.1.erase z)| with hx
    have h1 : |h1_root_c S lam A W N z (I.1.erase z)| ≤ x₀ + ∑ p ∈ P, x p := by
      unfold h1_root_c
      have hzero : ∀ l ∈ range N, l ∉ Ico (k + 1) N →
          ∑ a ∈ range (z.length + 1), h1_root_Y S lam A W l a z (I.1.erase z) = 0 := by
        intro l hl hnl
        apply sum_eq_zero
        intro a _
        unfold h1_root_Y
        rw [if_neg]
        intro h
        have := (h1_root_mem_truncPin.1 h).1.2
        simp only [mem_Ico, mem_range] at hl hnl
        omega
      rw [← sum_subset (fun l hl => mem_range.2 (mem_Ico.1 hl).2) hzero, hzk]
      calc |h1_root_dir S A z (I.1.erase z) - ∑ l ∈ Ico (k + 1) N, ∑ a ∈ range (k + 1),
            h1_root_Y S lam A W l a z (I.1.erase z)|
          ≤ x₀ + |∑ l ∈ Ico (k + 1) N, ∑ a ∈ range (k + 1),
            h1_root_Y S lam A W l a z (I.1.erase z)| := habs _ _
        _ ≤ x₀ + ∑ l ∈ Ico (k + 1) N, ∑ a ∈ range (k + 1),
            |h1_root_Y S lam A W l a z (I.1.erase z)| :=
          add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun l _ => abs_sum_le_sum_abs _ _))
        _ = x₀ + ∑ p ∈ P, x p := by rw [hP, sum_product]
    have h2 := h1_root_holder_w (insertNone P) hb
      (fun o => Option.elim o 1 (fun p => θ ^ (p.1 - p.2))) (fun o => Option.elim o x₀ x)
      (fun o => by cases o <;> simp [pow_pos hθ0]) (fun o => by cases o <;> simp [hx₀, hx])
    rw [sum_insertNone, sum_insertNone, sum_insertNone] at h2
    simp only [Option.elim, Real.one_rpow, div_one] at h2
    have hW : 1 + ∑ p ∈ P, θ ^ (p.1 - p.2) ≤ Wt := by
      rw [hWt]
      linarith [h1_root_geom hθ0 hθ1 k N]
    have hS0 : 0 ≤ x₀ ^ b + ∑ p ∈ P, x p ^ b / (θ ^ (p.1 - p.2)) ^ (b - 1) :=
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sum_nonneg fun p _ => div_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (pow_nonneg hθ0.le _) _))
    calc |h1_root_c S lam A W N z (I.1.erase z)| ^ b ≤ (x₀ + ∑ p ∈ P, x p) ^ b :=
          Real.rpow_le_rpow (abs_nonneg _) h1 hb0.le
      _ ≤ (1 + ∑ p ∈ P, θ ^ (p.1 - p.2)) ^ (b - 1) *
            (x₀ ^ b + ∑ p ∈ P, x p ^ b / (θ ^ (p.1 - p.2)) ^ (b - 1)) := h2
      _ ≤ Wt ^ (b - 1) * (x₀ ^ b + ∑ p ∈ P, x p ^ b / (θ ^ (p.1 - p.2)) ^ (b - 1)) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hW hb1) hS0
  have hconv : ∀ z ∈ level S k, Dd ^ k * |h1_root_c S lam A W N z (I.1.erase z)| ^ b ≤
      Wt ^ (b - 1) * (Dd ^ k * |h1_root_dir S A z (I.1.erase z)| ^ b + ∑ p ∈ P,
        1 / (θ ^ (p.1 - p.2)) ^ (b - 1) *
          (Dd ^ k * |h1_root_Y S lam A W p.1 p.2 z (I.1.erase z)| ^ b)) := by
    intro z hz
    calc Dd ^ k * |h1_root_c S lam A W N z (I.1.erase z)| ^ b
        ≤ Dd ^ k * (Wt ^ (b - 1) * (|h1_root_dir S A z (I.1.erase z)| ^ b + ∑ p ∈ P,
          |h1_root_Y S lam A W p.1 p.2 z (I.1.erase z)| ^ b / (θ ^ (p.1 - p.2)) ^ (b - 1))) :=
          mul_le_mul_of_nonneg_left (hcz z hz) (pow_nonneg hDd0 k)
      _ = _ := by
          rw [mul_left_comm, mul_add, mul_sum]
          congr 2
          refine sum_congr rfl fun p _ => ?_
          ring
  calc ∑ z ∈ level S k, Dd ^ k * |h1_root_c S lam A W N z (I.1.erase z)| ^ b
      ≤ ∑ z ∈ level S k, Wt ^ (b - 1) * (Dd ^ k * |h1_root_dir S A z (I.1.erase z)| ^ b +
          ∑ p ∈ P, 1 / (θ ^ (p.1 - p.2)) ^ (b - 1) *
            (Dd ^ k * |h1_root_Y S lam A W p.1 p.2 z (I.1.erase z)| ^ b)) := sum_le_sum hconv
    _ = Wt ^ (b - 1) * (∑ z ∈ level S k, Dd ^ k * |h1_root_dir S A z (I.1.erase z)| ^ b +
          ∑ p ∈ P, 1 / (θ ^ (p.1 - p.2)) ^ (b - 1) *
            ∑ z ∈ level S k, Dd ^ k * |h1_root_Y S lam A W p.1 p.2 z (I.1.erase z)| ^ b) := by
        rw [← mul_sum, sum_add_distrib, sum_comm]
        congr 2
        exact sum_congr rfl fun p _ => (mul_sum _ _ _).symm
    _ ≤ Wt ^ (b - 1) * (C₂ + ∑ p ∈ P, 1 / (θ ^ (p.1 - p.2)) ^ (b - 1) *
          (C₃ * (θ ^ b) ^ (p.1 - p.2))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hWt0.le _)
        apply add_le_add (h1_root_dirbound S A hb hAbd I k)
        apply sum_le_sum
        intro p hp
        exact mul_le_mul_of_nonneg_left (hYp p hp) (div_nonneg zero_le_one
          (Real.rpow_nonneg (pow_nonneg hθ0.le _) _))
    _ = Wt ^ (b - 1) * (C₂ + C₃ * ∑ p ∈ P, θ ^ (p.1 - p.2)) := by
        congr 2
        rw [mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_left_comm, h1_root_wcancel hθ0]
    _ ≤ Wt ^ (b - 1) * (C₂ + C₃ * (1 / (1 - θ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (h1_root_geom hθ0 hθ1 k N) hC₃0)) (Real.rpow_nonneg hWt0.le _)

end Bounds

/-! ### The node -/

/-- **(H1) for the root** (node `h1_root`; verbatim restatement of the frozen statement as the
conclusion), from the frozen statements `h2u`, `h9`, `weak`, `tree_rec`, `cfg_split`, `reroot`
(hypotheses, verbatim at universe `0`, in `may_assume` order; `weak_pt` is not used). heat.md (H1):
"We will prove, for some fixed `b>2`, `σ_o−μσ_o=Σ_zc_zD_z`, `c_z` omits `σ_z`,
`Σ_{|z|=k}d^{−k}|d^kc_z|^b≤C` at every assignment." -/
theorem h1_root
    (H_h2u : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
              ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
            (∀ β ⊆ level S l, ∑ s ∈ level S l,
              ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
            (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
              ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
                Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                  K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))))
    (H_h9 : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ)
      (hlam : ∀ v ∈ S, 0 < lam v) (l : ℕ)
      (a : Finset (List α) → List α → Finset (List α) → ℝ)
      (ha : ∀ β' ⊆ level S (l + 1), ∀ β ⊆ level (trunc1 S l β') l,
        condLev (trunc1 S l β') lam l (fun J => ind [] J - occMsg (trunc1 S l β') lam []) β =
          ∑ s ∈ level (trunc1 S l β') l,
            a β' s (β.erase s) * condLev (trunc1 S l β') lam l (Ysh (trunc1 S l β') lam s) β)
      (I : Cfg S),
      condLev S lam l (ind []) (lev l I.1) - condLev S lam (l + 1) (ind []) (lev (l + 1) I.1) =
        ∑ s ∈ level S l, a (lev (l + 1) I.1) s ((lev l I.1).erase s) * hD lam s I.1 -
        ∑ s ∈ level S l, a (lev (l + 1) I.1) s ((lev l I.1).erase s) *
          occMsg (trunc1 S l (lev (l + 1) I.1)) lam s *
            (parInd s I.1 - condLev S lam l (parInd s) (lev l I.1)))
    (H_weak : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤
                C * (d : ℝ) ^ (b * ε * k)))
    (H_tree_rec : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    (H_cfg_split : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    (H_reroot : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α),
      (∀ (d : ℕ) (lamLo : ℝ), HeatTree d lamLo S lam →
        HeatTree d lamLo (shiftS S v) (shiftL lam v)) ∧
      (∀ f : Finset (List α) → ℝ,
        hcE (subtree S v) lam (fun J => f (J.image (fun γ => γ.drop v.length))) =
          hcE (shiftS S v) (shiftL lam v) f) ∧
      (∀ γ : List α, occMsg S lam (v ++ γ) = occMsg (shiftS S v) (shiftL lam v) γ) ∧
      (∀ (γ : List α) (J : Finset (List α)), J ⊆ subtree S v →
        hD lam (v ++ γ) J = hD (shiftL lam v) γ (J.image (fun δ => δ.drop v.length))))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
            ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C) := by
  obtain ⟨ρ₂, hρ₂, H2⟩ := H_h2u hd hlo
  obtain ⟨ρw, hρw, Hw⟩ := H_weak hd hlo
  refine ⟨min ρ₂ ρw, lt_min hρ₂ hρw, fun b hb hbρ => ?_⟩
  have hb2 : b ≤ ρ₂ := le_trans hbρ (min_le_left _ _)
  have hbw : b ≤ ρw := le_trans hbρ (min_le_right _ _)
  have hb1 : 1 ≤ b := by linarith
  obtain ⟨h₀, C₂, K, hC₂, -, HA⟩ := H2 b hb hb2
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hlc := lamc_pos hd
  set βc := lamc d / (1 + lamc d) with hβc
  have hβ0 : 0 < βc := div_pos hlc (by linarith)
  have hβ1 : βc < 1 := by rw [hβc, div_lt_one (by linarith)]; linarith
  -- the loss exponent: `d^ε = 2/(1+β)`, so `θ = β d^ε = 2β/(1+β) < 1`
  have hlogd : 0 < Real.log d := Real.log_pos (by linarith)
  have hq : 1 < 2 / (1 + βc) := by rw [lt_div_iff₀ (by linarith)]; linarith
  set ε := Real.log (2 / (1 + βc)) / Real.log d with hε
  have hε0 : 0 < ε := div_pos (Real.log_pos hq) hlogd
  have hdε : (d : ℝ) ^ ε = 2 / (1 + βc) := by
    have e : Real.log d * ε = Real.log (2 / (1 + βc)) := by
      rw [hε]
      field_simp
    rw [Real.rpow_def_of_pos hdpos, e, Real.exp_log (by positivity)]
  set θ := (d : ℝ) ^ ε * βc with hθ
  have hθ0 : 0 < θ := mul_pos (Real.rpow_pos_of_pos hdpos _) hβ0
  have hθ1 : θ < 1 := by
    rw [hθ, hdε, div_mul_eq_mul_div, div_lt_one (by linarith)]
    linarith
  set E := (d : ℝ) ^ (b * ε) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow (by linarith) (by positivity)
  have hEθ : E * βc ^ b = θ ^ b := by
    rw [hE, hθ, Real.mul_rpow (Real.rpow_nonneg hdpos.le _) hβ0.le, ← Real.rpow_mul hdpos.le,
      mul_comm ε b]
  obtain ⟨Cw, hCw, HW⟩ := Hw b hb hbw ε hε0
  refine ⟨(1 + 1 / (1 - θ) ^ 2) ^ (b - 1) * (C₂ + Cw * C₂ * 2 ^ (b - 1) * (1 / (1 - θ) ^ 2)),
    by positivity, fun α _ _ S lam hS => ?_⟩
  have hlam : ∀ v ∈ S, 0 < lam v := fun v hv => lt_of_lt_of_le hlo (hS.lam_lo v hv)
  -- the (H2) families on the truncated trees
  have hR : ∀ (l : ℕ) (β' : Finset (List α)), HeatTree d lamLo (trunc1 S l β') lam :=
    fun l β' => h1_root_heat_sub hS (h1_root_trunc1_sub S l β')
  choose A hA1 hA2 _ using fun (l : ℕ) (β' : Finset (List α)) => HA α (trunc1 S l β') lam (hR l β') l
  -- the weak families on the re-rooted subtrees of `truncPin`
  have hTv : ∀ (l : ℕ) (β : Finset (List α)) (v : List α),
      HeatTree d lamLo (shiftS (truncPin S l β) v) (shiftL lam v) := fun l β v =>
    (H_reroot (truncPin S l β) lam v).1 d lamLo
      (h1_root_heat_sub hS (h1_root_truncPin_sub S l β))
  choose W hW1 hW2 using fun (l : ℕ) (β : Finset (List α)) (v : List α) =>
    HW α (shiftS (truncPin S l β) v) (shiftL lam v) (hTv l β v)
  set N := S.sup List.length + 1 with hNdef
  have hN : ∀ z ∈ S, z.length < N := fun z hz => Nat.lt_succ_of_le (le_sup (f := List.length) hz)
  refine ⟨h1_root_c S lam A W N, fun I => ?_, fun I k => ?_⟩
  · -- the identity
    refine h1_root_identity S lam A W hlam (fun l I => H_h9 S lam hlam l (A l)
      (fun β' _ β hβ => hA1 l β' β hβ) I) (fun l β u hu => h1_root_marg_step
        (fun S lam v F => H_cfg_split S lam v F) (truncPin S l β) lam
        (fun v hv => hlam v (h1_root_truncPin_sub S l β hv)) u hu)
      (fun l β v J => h1_root_inn_expand (truncPin S l β) lam v ?_
        (H_reroot (truncPin S l β) lam v).2.2.2 (W l β v) (hW1 l β v) J) N hN I
    have h := (H_reroot (truncPin S l β) lam v).2.2.1 []
    rw [List.append_nil, occMsg_nil] at h
    exact h
  · -- the bound
    have hconv : ∀ (m : ℕ) (x : ℝ), ((d : ℝ)⁻¹) ^ m * |(d : ℝ) ^ m * x| ^ b =
        ((d : ℝ) ^ (b - 1)) ^ m * |x| ^ b := fun m x => h1_root_conv hdpos b m x
    simp_rw [hconv]
    refine h1_root_bound hd S lam A W hS.card_le hS.branch hβ0 (fun X hX u =>
      h1_root_occ_mem (fun S lam h v => H_tree_rec S lam h v) hd X lam
        (fun v hv => ⟨hlam v (hX hv), hS.lam_hi v (hX hv)⟩) u) hb1 hC₂ hCw hE1 hθ0 hθ1 hEθ
      (fun l β' β hβ => ?_) (fun l β v I' m => ?_) N I k
    · have h := hA2 l β' β hβ
      simp_rw [hconv] at h
      exact h
    · have h := hW2 l β v I' m
      simp_rw [hconv] at h
      rw [Real.rpow_mul_natCast hdpos.le] at h
      exact h

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **(H1) for the root** (node `h1_root`), under the name requested by the prover task: the
implication from the frozen statements `h2u`, `h9`, `weak`, `tree_rec`, `cfg_split`, `reroot`
(verbatim, at universe `0`, in `may_assume` order) to the frozen statement of
`CritFPTAS.SCHeat.h1_root` (`SCHeatNodes.lean`); proof `CritFPTAS.SCHeat.N.h1_root`. heat.md (H1):
"We will prove, for some fixed `b>2`, `σ_o−μσ_o=Σ_zc_zD_z`, `c_z` omits `σ_z`,
`Σ_{|z|=k}d^{−k}|d^kc_z|^b≤C` at every assignment." -/
theorem h1_root_proof
    (H_h2u : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
              ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
            (∀ β ⊆ level S l, ∑ s ∈ level S l,
              ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
            (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
              ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
                Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                  K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))))
    (H_h9 : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ)
      (hlam : ∀ v ∈ S, 0 < lam v) (l : ℕ)
      (a : Finset (List α) → List α → Finset (List α) → ℝ)
      (ha : ∀ β' ⊆ level S (l + 1), ∀ β ⊆ level (trunc1 S l β') l,
        condLev (trunc1 S l β') lam l (fun J => ind [] J - occMsg (trunc1 S l β') lam []) β =
          ∑ s ∈ level (trunc1 S l β') l,
            a β' s (β.erase s) * condLev (trunc1 S l β') lam l (Ysh (trunc1 S l β') lam s) β)
      (I : Cfg S),
      condLev S lam l (ind []) (lev l I.1) - condLev S lam (l + 1) (ind []) (lev (l + 1) I.1) =
        ∑ s ∈ level S l, a (lev (l + 1) I.1) s ((lev l I.1).erase s) * hD lam s I.1 -
        ∑ s ∈ level S l, a (lev (l + 1) I.1) s ((lev l I.1).erase s) *
          occMsg (trunc1 S l (lev (l + 1) I.1)) lam s *
            (parInd s I.1 - condLev S lam l (parInd s) (lev l I.1)))
    (H_weak : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤
                C * (d : ℝ) ^ (b * ε * k)))
    (H_tree_rec : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    (H_cfg_split : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    (H_reroot : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α),
      (∀ (d : ℕ) (lamLo : ℝ), HeatTree d lamLo S lam →
        HeatTree d lamLo (shiftS S v) (shiftL lam v)) ∧
      (∀ f : Finset (List α) → ℝ,
        hcE (subtree S v) lam (fun J => f (J.image (fun γ => γ.drop v.length))) =
          hcE (shiftS S v) (shiftL lam v) f) ∧
      (∀ γ : List α, occMsg S lam (v ++ γ) = occMsg (shiftS S v) (shiftL lam v) γ) ∧
      (∀ (γ : List α) (J : Finset (List α)), J ⊆ subtree S v →
        hD lam (v ++ γ) J = hD (shiftL lam v) γ (J.image (fun δ => δ.drop v.length))))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
            ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C) :=
  N.h1_root H_h2u H_h9 H_weak H_tree_rec H_cfg_split H_reroot hd hlo

end CritFPTAS.SCHeat

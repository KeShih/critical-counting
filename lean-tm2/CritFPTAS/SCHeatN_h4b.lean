import CritFPTAS.SCHeatDefs

/-!
# SC-HEAT node `h4b` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§11.2 convention, §11.3
plan, §12 this proof). This file proves the frozen statement `CritFPTAS.SCHeat.h4b` of
`SCHeatNodes.lean` (restated verbatim below as `CritFPTAS.SCHeat.N.h4b`, with the alias
`CritFPTAS.SCHeat.h4b_proof`) from four of its five `may_assume` entries, `h3`, `h4a`, `c5_msg`,
`cfg_split`, taken as the explicit hypotheses `H_h3`, `H_h4a`, `H_c5_msg`, `H_cfg_split` (verbatim
the frozen statements, at `α : Type`, the universe at which `h4b` uses them). `tree_rec` is not
needed. It does **not** import `SCHeatNodes`.

heat.md (H4): "`E(H_v−1)²≤Ce^{−ch}` … For the second, by (H3) the variance equals
`p_v²E_⊗[H_v(∏_iH_i−1)²]`. Divide by `p_v` and use the first bound and independence. As `h→∞` the
result is bounded by `(1+o(1))Σ_ip_vp_i max_iE(H_i−1)²/p_i`. By (C5) the sum of `p_vp_i` is at most
`1/d` on noninitial rows."

## Proof

* **Gibbs layer** (sorry-free, from the definitions and `cfg_split` only).
  - `h4b_sw_vac`: summing against `1 − σ_x` is summing over the configurations of `X ∖ {x}`.
  - `h4b_level_split`: a configuration of `T_u` (the subtree of `u`) is a configuration `L` of its
    part at depth `≥ l` and a configuration of `subtree (truncPin S l (lev l L)) u` (direct
    bijection, `Finset.sum_fiberwise_of_maps_to`, `Finset.sum_nbij'`).
  - `h4b_markov`: hence `E_{T_u}[σ_u ψ(B_l)] = E_{T_u}[p*_u(B_l) ψ(B_l)]` (`p*_u = postMsg`).
  - `h4b_density`: `E_{T_u}[H_u φ(B_l)] = E_{T_u∖u}[φ(B_l)]` (heat.md: "relative to the independent
    product of the child observation laws the density of the data under the parent law is
    `H_v^{-1}`"), using `q_u Z(T_u) = Z(T_u ∖ u)` (`h4b_q_mul`). In particular `E_{T_c} H_c = 1`
    ("Under the original descendant law, `E H_v = 1`").
  - `h4b_forest_split`, `h4b_prod_aux`, `h4b_prodE`: the law of `T_u ∖ u` is the product of the
    child laws (`cfg_split` at each child, else-branch, induction over the children), for
    integrands `∏ᵢ gᵢ(B_l)` with `gᵢ` local to the child subtree (`h4b_Hrat_local`).
* **Variance recursion** `h4b_step`: with `X = ∏ᵢ H_{ui}` and `H_u = 1/(q_u + p_uX)` (`h3`),
  `V_u = E_{T_u∖u}[H_u] − 1 = −p_u(E X − 1) + p_u² E[(X−1)²H_u] ≤ p_u² M (∏ᵢ(1+V_{ui}) − 1)`, where
  `E X = ∏ E H_{ui} = 1`, `E X² = ∏(1+V_{ui})` (independence) and `M ≥ sup H_u`. Non-free children
  have `H ≡ 1`, `V = 0` (`h4b_Hrat_not_mem`, `h4b_V_not_mem`).
* **Iteration** (main theorem). `h4a` gives `M = 1 + C/√(1+h)` and `V_{ui} ≤ C²/h`; `c5_msg` at
  `b = 2` gives `Σᵢ p_u p_{ui} ≤ 1/d` off the root (`hrow`). With `h₁ = ⌈64C² + 8(d+1)C²⌉₊ + 1`,
  for `h > h₁`: `M ≤ 9/8`, `ΣᵢV_{ui} ≤ 1/8`, `∏(1+V) − 1 ≤ (5/4)ΣV` (`h4b_prod_sub_one_le`), so
  `V_u ≤ (45/32)p_u² B_{h−1} Σᵢp_{ui} ≤ (45/64)p_u B_{h−1} ≤ (3/4)p_u B_{h−1}` on noninitial rows
  (`key`: `V_u ≤ p_u B₀(3/4)^{h−h₁}`); for `h ≤ h₁` the crude bound `V_u ≤ p_u B₀` (`crude`),
  `B₀ = (1+C)((1+C²)^{d+1} − 1)`. The root (degree `≤ d+1`) costs one row with `Σᵢp_{ui} ≤ d+1`.
  Constants: `c = log(4/3)`, `C' = C² + 2(d+1)B₀(4/3)^{h₁+1}`, chosen after `d, λ₋` only.

Reused: `SCAn.Poisson.mem_indepSets_iff`, the `SCHeatDefs` definitions (`hcE`, `wt`, `Cfg`,
`subtree`, `truncPin`, `postMsg`, `Hrat`, `lev`, `level`, `msgRow`, `HeatTree`); Mathlib
`Finset.sum_fiberwise_of_maps_to`, `Finset.sum_nbij'`, `Finset.sum_coe_sort`, `Finset.prod_union`,
`Finset.prod_div_distrib`, `Finset.induction_on`, `Real.add_one_le_exp`, `Real.abs_exp_sub_one_le`,
`Real.exp_sum`, `Real.exp_nat_mul`, `Real.rpow_two`, `List.prefix_of_prefix_length_le`,
`List.IsPrefix.eq_of_length`, `List.dropLast_append_getLast`, `List.dropLast_prefix`. New
definitions: `h4b_sw` (the unnormalized Gibbs sum), `h4b_empty`, `h4b_V` (`= E_c(H_c−1)²`, the
quantity of the statement).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Unnormalized Gibbs sums -/

/-- The unnormalized Gibbs sum `Σ_I wt(I) f(I)` over the configurations of `X`. -/
def h4b_sw (X : Finset (List α)) (lam : List α → ℝ) (f : Finset (List α) → ℝ) : ℝ :=
  ∑ I : Cfg X, wt X lam I * f I.1

lemma h4b_sw_eq (X : Finset (List α)) (lam : List α → ℝ) (f : Finset (List α) → ℝ) :
    h4b_sw X lam f = ∑ I ∈ indepSets (treeG α) X, (∏ v ∈ I, lam v) * f I := by
  unfold h4b_sw wt hcWt
  exact Finset.sum_coe_sort (indepSets (treeG α) X) (fun I => (∏ v ∈ I, lam v) * f I)

lemma h4b_hcE_eq (X : Finset (List α)) (lam : List α → ℝ) (f : Finset (List α) → ℝ) :
    hcE X lam f = h4b_sw X lam f / h4b_sw X lam (fun _ => 1) := by
  unfold hcE hcZ h4b_sw
  simp only [mul_one]

lemma h4b_sw_congr (X : Finset (List α)) (lam : List α → ℝ) {f g : Finset (List α) → ℝ}
    (h : ∀ I : Cfg X, f I.1 = g I.1) : h4b_sw X lam f = h4b_sw X lam g := by
  unfold h4b_sw
  exact sum_congr rfl fun I _ => by rw [h I]

lemma h4b_sw_add (X : Finset (List α)) (lam : List α → ℝ) (f g : Finset (List α) → ℝ) :
    h4b_sw X lam (fun J => f J + g J) = h4b_sw X lam f + h4b_sw X lam g := by
  unfold h4b_sw
  rw [← sum_add_distrib]
  exact sum_congr rfl fun I _ => by ring

lemma h4b_sw_smul (X : Finset (List α)) (lam : List α → ℝ) (c : ℝ) (f : Finset (List α) → ℝ) :
    h4b_sw X lam (fun J => c * f J) = c * h4b_sw X lam f := by
  unfold h4b_sw
  rw [mul_sum]
  exact sum_congr rfl fun I _ => by ring

lemma h4b_sw_sub (X : Finset (List α)) (lam : List α → ℝ) (f g : Finset (List α) → ℝ) :
    h4b_sw X lam (fun J => f J - g J) = h4b_sw X lam f - h4b_sw X lam g := by
  unfold h4b_sw
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun I _ => by ring

lemma h4b_wt_nonneg {X : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ X, 0 ≤ lam v)
    (I : Cfg X) : 0 ≤ wt X lam I :=
  prod_nonneg fun v hv => hlam v (((mem_indepSets_iff (treeG α)).1 I.2).1 hv)

lemma h4b_sw_mono {X : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ X, 0 ≤ lam v)
    {f g : Finset (List α) → ℝ} (h : ∀ I : Cfg X, f I.1 ≤ g I.1) :
    h4b_sw X lam f ≤ h4b_sw X lam g := by
  unfold h4b_sw
  exact sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (h I) (h4b_wt_nonneg hlam I)

/-- The empty configuration. -/
def h4b_empty (X : Finset (List α)) : Cfg X :=
  ⟨∅, (mem_indepSets_iff (treeG α)).2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩⟩

lemma h4b_Z_pos {X : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ X, 0 ≤ lam v) :
    0 < h4b_sw X lam (fun _ => 1) := by
  unfold h4b_sw
  have h1 : wt X lam (h4b_empty X) * 1 = 1 := by
    unfold wt hcWt h4b_empty; simp
  have h2 : wt X lam (h4b_empty X) * 1 ≤ ∑ I : Cfg X, wt X lam I * 1 :=
    single_le_sum (f := fun I => wt X lam I * 1)
      (fun I _ => by rw [mul_one]; exact h4b_wt_nonneg hlam I) (mem_univ _)
  linarith

lemma h4b_sw_empty (lam : List α → ℝ) (f : Finset (List α) → ℝ) :
    h4b_sw (∅ : Finset (List α)) lam f = f ∅ := by
  rw [h4b_sw_eq]
  have : indepSets (treeG α) (∅ : Finset (List α)) = {∅} := by
    ext I
    rw [mem_indepSets_iff (treeG α), mem_singleton, subset_empty]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, fun x hx => absurd hx (notMem_empty x)⟩
  rw [this, sum_singleton, prod_empty, one_mul]

/-! ### Linearity of the Gibbs expectation -/

lemma h4b_hcE_congr (X : Finset (List α)) (lam : List α → ℝ) {f g : Finset (List α) → ℝ}
    (h : ∀ I : Cfg X, f I.1 = g I.1) : hcE X lam f = hcE X lam g := by
  rw [h4b_hcE_eq, h4b_hcE_eq, h4b_sw_congr X lam h]

lemma h4b_hcE_add (X : Finset (List α)) (lam : List α → ℝ) (f g : Finset (List α) → ℝ) :
    hcE X lam (fun J => f J + g J) = hcE X lam f + hcE X lam g := by
  rw [h4b_hcE_eq, h4b_hcE_eq, h4b_hcE_eq, h4b_sw_add, add_div]

lemma h4b_hcE_sub (X : Finset (List α)) (lam : List α → ℝ) (f g : Finset (List α) → ℝ) :
    hcE X lam (fun J => f J - g J) = hcE X lam f - hcE X lam g := by
  rw [h4b_hcE_eq, h4b_hcE_eq, h4b_hcE_eq, h4b_sw_sub, sub_div]

lemma h4b_hcE_smul (X : Finset (List α)) (lam : List α → ℝ) (c : ℝ) (f : Finset (List α) → ℝ) :
    hcE X lam (fun J => c * f J) = c * hcE X lam f := by
  rw [h4b_hcE_eq, h4b_hcE_eq, h4b_sw_smul, mul_div_assoc]

lemma h4b_hcE_const {X : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ X, 0 ≤ lam v)
    (c : ℝ) : hcE X lam (fun _ => c) = c := by
  rw [h4b_hcE_eq]
  have h := (h4b_Z_pos hlam).ne'
  have : h4b_sw X lam (fun _ => c) = c * h4b_sw X lam (fun _ => 1) := by
    rw [← h4b_sw_smul]; exact h4b_sw_congr X lam fun I => by ring
  rw [this, mul_div_assoc, div_self h, mul_one]

lemma h4b_hcE_mono {X : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ X, 0 ≤ lam v)
    {f g : Finset (List α) → ℝ} (h : ∀ I : Cfg X, f I.1 ≤ g I.1) :
    hcE X lam f ≤ hcE X lam g := by
  rw [h4b_hcE_eq, h4b_hcE_eq]
  exact div_le_div_of_nonneg_right (h4b_sw_mono hlam h) (h4b_Z_pos hlam).le

lemma h4b_hcE_le_const {X : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ X, 0 ≤ lam v)
    {f : Finset (List α) → ℝ} {c : ℝ} (h : ∀ I : Cfg X, f I.1 ≤ c) : hcE X lam f ≤ c := by
  have := h4b_hcE_mono hlam (g := fun _ => c) h
  rwa [h4b_hcE_const hlam] at this

lemma h4b_hcE_nonneg {X : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ X, 0 ≤ lam v)
    {f : Finset (List α) → ℝ} (h : ∀ I : Cfg X, 0 ≤ f I.1) : 0 ≤ hcE X lam f := by
  have := h4b_hcE_mono hlam (f := fun _ => 0) h
  rwa [h4b_hcE_const hlam] at this


/-! ### Vacancy at a site -/

lemma h4b_indep_erase (X : Finset (List α)) (x : List α) :
    indepSets (treeG α) (X.erase x) = (indepSets (treeG α) X).filter (fun I => x ∉ I) := by
  ext I
  rw [mem_filter, mem_indepSets_iff (treeG α), mem_indepSets_iff (treeG α)]
  constructor
  · rintro ⟨hIX, hI⟩
    exact ⟨⟨hIX.trans (erase_subset _ _), hI⟩, fun hx => (mem_erase.1 (hIX hx)).1 rfl⟩
  · rintro ⟨⟨hIX, hI⟩, hx⟩
    refine ⟨fun y hy => mem_erase.2 ⟨?_, hIX hy⟩, hI⟩
    rintro rfl
    exact hx hy

/-- Summing against the vacancy indicator of `x` is summing over the configurations of `X ∖ {x}`. -/
lemma h4b_sw_vac (X : Finset (List α)) (lam : List α → ℝ) (x : List α)
    (g : Finset (List α) → ℝ) :
    h4b_sw X lam (fun J => (1 - ind x J) * g J) = h4b_sw (X.erase x) lam g := by
  rw [h4b_sw_eq, h4b_sw_eq, h4b_indep_erase, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  by_cases hx : x ∈ I <;> simp [ind, hx]

/-! ### The level split (Markov property across the observation level) -/

lemma h4b_mem_A {S : Finset (List α)} {l : ℕ} {β : Finset (List α)} {u γ : List α} :
    γ ∈ subtree (truncPin S l β) u ↔
      ((γ ∈ S ∧ γ.length < l) ∧ ∀ s ∈ β, s.dropLast ≠ γ) ∧ u <+: γ := by
  simp only [subtree, truncPin, mem_filter]

lemma h4b_adj_cross {l : ℕ} {x y : List α} (hx : l ≤ x.length) (hy : y.length < l)
    (h : treeAdj x y ∨ treeAdj y x) : x.length = l ∧ x.dropLast = y := by
  unfold treeAdj at h
  rcases h with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · simp at hy; omega
  · simp at hx ⊢; omega
  · simp at hx ⊢; omega
  · simp at hy; omega

/-- **Level split.** A configuration of the subtree of `u` is a configuration `L` of its part at
depth `≥ l` together with a configuration of the part above level `l` avoiding the parents of the
occupied level-`l` sites of `L`, i.e. of `subtree (truncPin S l (lev l L)) u`. -/
lemma h4b_level_split (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (u : List α)
    (g : Finset (List α) → ℝ) :
    h4b_sw (subtree S u) lam g =
      ∑ L ∈ indepSets (treeG α) ((subtree S u).filter (fun γ => l ≤ γ.length)),
        (∏ v ∈ L, lam v) *
          h4b_sw (subtree (truncPin S l (lev l L)) u) lam (fun K => g (L ∪ K)) := by
  have hmaps : ∀ J ∈ indepSets (treeG α) (subtree S u),
      J.filter (fun γ => l ≤ γ.length) ∈
        indepSets (treeG α) ((subtree S u).filter (fun γ => l ≤ γ.length)) := by
    intro J hJ
    rw [mem_indepSets_iff (treeG α)] at hJ ⊢
    exact ⟨filter_subset_filter _ hJ.1,
      fun x hx y hy => hJ.2 x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩
  rw [h4b_sw_eq, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun L hL => ?_
  rw [h4b_sw_eq, mul_sum]
  rw [mem_indepSets_iff (treeG α)] at hL
  have hLl : ∀ γ ∈ L, l ≤ γ.length := fun γ hγ => (mem_filter.1 (hL.1 hγ)).2
  have hLT : ∀ γ ∈ L, γ ∈ subtree S u := fun γ hγ => (mem_filter.1 (hL.1 hγ)).1
  refine sum_nbij' (fun J => J.filter (fun γ => γ.length < l)) (fun K => L ∪ K) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    rw [mem_filter, mem_indepSets_iff (treeG α)] at hJ
    obtain ⟨⟨hJT, hJi⟩, hJL⟩ := hJ
    rw [mem_indepSets_iff (treeG α)]
    refine ⟨fun γ hγ => ?_, fun x hx y hy => hJi x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩
    rw [mem_filter] at hγ
    have hγT := hJT hγ.1
    rw [subtree, mem_filter] at hγT
    rw [h4b_mem_A]
    refine ⟨⟨⟨hγT.1, hγ.2⟩, fun s hs hsγ => ?_⟩, hγT.2⟩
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
    refine ⟨⟨union_subset (fun γ hγ => hLT γ hγ) (fun γ hγ => ?_), ?_⟩, ?_⟩
    · have := h4b_mem_A.1 (hK.1 hγ)
      rw [subtree, mem_filter]
      exact ⟨this.1.1.1, this.2⟩
    · intro x hx y hy hxy
      rw [mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hL.2 x hx y hy hxy
      · have hyA := h4b_mem_A.1 (hK.1 hy)
        obtain ⟨h1, h2⟩ := h4b_adj_cross (hLl x hx) hyA.1.1.2 (Or.inl hxy)
        exact hyA.1.2 x (mem_filter.2 ⟨hx, h1⟩) h2
      · have hxA := h4b_mem_A.1 (hK.1 hx)
        obtain ⟨h1, h2⟩ := h4b_adj_cross (hLl y hy) hxA.1.1.2 (Or.inr hxy)
        exact hxA.1.2 y (mem_filter.2 ⟨hy, h1⟩) h2
      · exact hK.2 x hx y hy hxy
    · ext γ
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hγ | hγ, hl⟩
        · exact hγ
        · exact absurd hl (not_le.2 (h4b_mem_A.1 (hK.1 hγ)).1.1.2)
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
      exact ⟨Or.inr hγ, (h4b_mem_A.1 (hK.1 hγ)).1.1.2⟩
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

lemma h4b_marg_mul (X : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ X, 0 ≤ lam v)
    (x : List α) : marg X lam x * h4b_sw X lam (fun _ => 1) = h4b_sw X lam (ind x) := by
  unfold marg
  rw [h4b_hcE_eq, div_mul_cancel₀ _ (h4b_Z_pos hlam).ne']

/-- **The Markov property at the observation level** (heat.md (H2)/(H3): `p*_u` is the posterior
occupancy of `u` given the observed level-`l` spins below it). -/
lemma h4b_markov (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ)
    (u : List α) (hul : u.length ≤ l) (ψ : Finset (List α) → ℝ) :
    h4b_sw (subtree S u) lam (fun J => ind u J * ψ (lev l J)) =
      h4b_sw (subtree S u) lam (fun J => postMsg S lam l (lev l J) u * ψ (lev l J)) := by
  rcases lt_or_eq_of_le hul with hlt | heq
  · rw [h4b_level_split S lam l u, h4b_level_split S lam l u]
    refine sum_congr rfl fun L hL => ?_
    rw [mem_indepSets_iff (treeG α)] at hL
    congr 1
    have hpost : postMsg S lam l (lev l L) u =
        marg (subtree (truncPin S l (lev l L)) u) lam u := by
      unfold postMsg occMsg
      rw [if_neg (ne_of_lt hlt)]
    have hA : ∀ K : Cfg (subtree (truncPin S l (lev l L)) u), ∀ γ ∈ K.1, γ.length < l :=
      fun K γ hγ => (h4b_mem_A.1 (((mem_indepSets_iff (treeG α)).1 K.2).1 hγ)).1.1.2
    have hlamA : ∀ v ∈ subtree (truncPin S l (lev l L)) u, 0 ≤ lam v :=
      fun v hv => hlam v (h4b_mem_A.1 hv).1.1.1
    have hlev : ∀ K : Cfg (subtree (truncPin S l (lev l L)) u), lev l (L ∪ K.1) = lev l L := by
      intro K
      unfold lev
      rw [filter_union]
      have : K.1.filter (fun γ => γ.length = l) = ∅ :=
        filter_eq_empty_iff.2 fun γ hγ => by have := hA K γ hγ; omega
      rw [this, union_empty]
    have huL : u ∉ L := fun h => by have := (mem_filter.1 (hL.1 h)).2; omega
    have hind : ∀ K : Cfg (subtree (truncPin S l (lev l L)) u), ind u (L ∪ K.1) = ind u K.1 := by
      intro K
      unfold ind
      simp [mem_union, huL]
    calc h4b_sw (subtree (truncPin S l (lev l L)) u) lam (fun K => ind u (L ∪ K) * ψ (lev l (L ∪ K)))
        = h4b_sw (subtree (truncPin S l (lev l L)) u) lam (fun K => ψ (lev l L) * ind u K) :=
          h4b_sw_congr _ lam fun K => by rw [hind K, hlev K, mul_comm]
      _ = ψ (lev l L) * h4b_sw (subtree (truncPin S l (lev l L)) u) lam (ind u) :=
          h4b_sw_smul _ lam _ _
      _ = ψ (lev l L) * (marg (subtree (truncPin S l (lev l L)) u) lam u *
            h4b_sw (subtree (truncPin S l (lev l L)) u) lam (fun _ => 1)) := by
          rw [h4b_marg_mul _ lam hlamA]
      _ = h4b_sw (subtree (truncPin S l (lev l L)) u) lam
            (fun K => (ψ (lev l L) * marg (subtree (truncPin S l (lev l L)) u) lam u) * 1) := by
          rw [h4b_sw_smul]; ring
      _ = _ := h4b_sw_congr _ lam fun K => by rw [hlev K, hpost]; ring
  · apply h4b_sw_congr
    intro I
    congr 1
    unfold postMsg
    rw [if_pos heq]
    unfold ind lev
    simp [mem_filter, heq]


/-! ### Messages: bounds, the vacancy probability, non-free sites -/

lemma h4b_sub_nonneg {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (u : List α) : ∀ v ∈ subtree S u, 0 ≤ lam v := fun v hv => hlam v (mem_filter.1 hv).1

lemma h4b_erase_nonneg {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (u : List α) : ∀ v ∈ (subtree S u).erase u, 0 ≤ lam v :=
  fun v hv => h4b_sub_nonneg hlam u v (mem_erase.1 hv).2

lemma h4b_cfg_sub {X : Finset (List α)} (I : Cfg X) : I.1 ⊆ X :=
  ((mem_indepSets_iff (treeG α)).1 I.2).1

lemma h4b_lev_sub {S J : Finset (List α)} (h : J ⊆ S) (l : ℕ) : lev l J ⊆ level S l :=
  fun _ hx => mem_filter.2 ⟨h (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩

lemma h4b_marg_nonneg {X : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ X, 0 ≤ lam v)
    (x : List α) : 0 ≤ marg X lam x :=
  h4b_hcE_nonneg hlam fun I => by unfold ind; split_ifs <;> norm_num

lemma h4b_marg_le_one {X : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ X, 0 ≤ lam v)
    (x : List α) : marg X lam x ≤ 1 :=
  h4b_hcE_le_const hlam fun I => by unfold ind; split_ifs <;> norm_num

lemma h4b_occ_nonneg {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (u : List α) : 0 ≤ occMsg S lam u := h4b_marg_nonneg (h4b_sub_nonneg hlam u) u

lemma h4b_occ_le_one {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (u : List α) : occMsg S lam u ≤ 1 := h4b_marg_le_one (h4b_sub_nonneg hlam u) u

lemma h4b_trunc_nonneg {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (l : ℕ) (β : Finset (List α)) : ∀ v ∈ truncPin S l β, 0 ≤ lam v :=
  fun v hv => hlam v (mem_filter.1 (mem_filter.1 hv).1).1

lemma h4b_post_le_one {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (l : ℕ) (β : Finset (List α)) (u : List α) : postMsg S lam l β u ≤ 1 := by
  unfold postMsg
  split_ifs
  · unfold ind; split_ifs <;> norm_num
  · exact h4b_occ_le_one (h4b_trunc_nonneg hlam l β) u

/-- `q_u Z(T_u) = Z(T_u ∖ {u})`. -/
lemma h4b_q_mul (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (u : List α) :
    (1 - occMsg S lam u) * h4b_sw (subtree S u) lam (fun _ => 1) =
      h4b_sw ((subtree S u).erase u) lam (fun _ => 1) := by
  rw [sub_mul, one_mul, occMsg, h4b_marg_mul _ lam (h4b_sub_nonneg hlam u),
    ← h4b_sw_vac (subtree S u) lam u (fun _ => 1), ← h4b_sw_sub]
  exact h4b_sw_congr _ lam fun I => by ring

lemma h4b_q_pos (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (u : List α) : 0 < 1 - occMsg S lam u := by
  have h := h4b_q_mul S lam hlam u
  have hZ := h4b_Z_pos (h4b_sub_nonneg hlam u)
  have hZ' := h4b_Z_pos (h4b_erase_nonneg hlam u)
  by_contra hneg
  have : (1 - occMsg S lam u) * h4b_sw (subtree S u) lam (fun _ => 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hZ.le
  linarith

lemma h4b_Hrat_nonneg {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (l : ℕ) (β : Finset (List α)) (u : List α) : 0 ≤ Hrat S lam l β u :=
  div_nonneg (by linarith [h4b_post_le_one hlam l β u]) (h4b_q_pos S lam hlam u).le

lemma h4b_marg_not_mem (X : Finset (List α)) (lam : List α → ℝ) {x : List α} (hx : x ∉ X) :
    marg X lam x = 0 := by
  unfold marg hcE
  rw [div_eq_zero_iff]
  left
  refine sum_eq_zero fun I _ => ?_
  have : x ∉ I.1 := fun h => hx (h4b_cfg_sub I h)
  simp [ind, this]

/-- At a non-free site `H ≡ 1` ("absent children have `H ≡ 1`"). -/
lemma h4b_Hrat_not_mem (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) {c : List α}
    (hc : c ∉ S) {β : Finset (List α)} (hβ : β ⊆ S) : Hrat S lam l β c = 1 := by
  have h1 : occMsg S lam c = 0 := h4b_marg_not_mem _ lam (fun h => hc (mem_filter.1 h).1)
  have h2 : postMsg S lam l β c = 0 := by
    unfold postMsg
    split_ifs
    · have : c ∉ β := fun h => hc (hβ h)
      simp [ind, this]
    · exact h4b_marg_not_mem _ lam
        (fun h => hc (mem_filter.1 (mem_filter.1 (mem_filter.1 h).1).1).1)
  unfold Hrat
  rw [h1, h2]
  norm_num

/-! ### The density of the parent law (heat.md (H3): "relative to the independent product of the
child observation laws the density of the data under the parent law is `H_v^{-1}`") -/

/-- **Density.** `E_{T_u}[H_u φ(B_l)] = E_{T_u ∖ u}[φ(B_l)]`: under the law with `u` deleted (the
product of the child laws) the data have density `1/H_u` relative to... equivalently `H_u` is the
density of the child-product law with respect to the parent law. -/
lemma h4b_density (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ)
    (u : List α) (hul : u.length ≤ l) (φ : Finset (List α) → ℝ) :
    hcE (subtree S u) lam (fun J => Hrat S lam l (lev l J) u * φ (lev l J)) =
      hcE ((subtree S u).erase u) lam (fun J => φ (lev l J)) := by
  have hq := h4b_q_pos S lam hlam u
  have hqZ := h4b_q_mul S lam hlam u
  have hZ := (h4b_Z_pos (h4b_sub_nonneg hlam u)).ne'
  have key : h4b_sw (subtree S u) lam (fun J => Hrat S lam l (lev l J) u * φ (lev l J)) *
      (1 - occMsg S lam u) = h4b_sw ((subtree S u).erase u) lam (fun J => φ (lev l J)) := by
    rw [← h4b_sw_vac (subtree S u) lam u, mul_comm, ← h4b_sw_smul]
    have e1 : h4b_sw (subtree S u) lam
        (fun J => (1 - occMsg S lam u) * (Hrat S lam l (lev l J) u * φ (lev l J))) =
        h4b_sw (subtree S u) lam
          (fun J => φ (lev l J) - postMsg S lam l (lev l J) u * φ (lev l J)) :=
      h4b_sw_congr _ lam fun I => by
        unfold Hrat
        field_simp [hq.ne']
    rw [e1, h4b_sw_sub, ← h4b_markov S lam hlam l u hul, ← h4b_sw_sub]
    exact h4b_sw_congr _ lam fun I => by ring
  rw [h4b_hcE_eq, h4b_hcE_eq, ← hqZ, ← key]
  field_simp

/-! ### Locality and the product structure below a vertex -/

/-- `H_c` depends only on the observed spins below `c`. -/
lemma h4b_Hrat_local (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (c : List α)
    {β β' : Finset (List α)}
    (h : β.filter (fun s => c <+: s) = β'.filter (fun s => c <+: s)) :
    Hrat S lam l β c = Hrat S lam l β' c := by
  have key : ∀ {β β' : Finset (List α)},
      β.filter (fun s => c <+: s) = β'.filter (fun s => c <+: s) →
      ∀ γ, c <+: γ → (∀ s ∈ β', s.dropLast ≠ γ) → (∀ s ∈ β, s.dropLast ≠ γ) := by
    intro β β' h γ hcγ hβ s hs hsγ
    have hcs : c <+: s := hcγ.trans (by rw [← hsγ]; exact List.dropLast_prefix s)
    have : s ∈ β.filter (fun s => c <+: s) := mem_filter.2 ⟨hs, hcs⟩
    rw [h] at this
    exact hβ s (mem_filter.1 this).1 hsγ
  have hmem : c ∈ β ↔ c ∈ β' := by
    constructor
    · intro hm
      have : c ∈ β.filter (fun s => c <+: s) := mem_filter.2 ⟨hm, List.prefix_refl c⟩
      rw [h] at this
      exact (mem_filter.1 this).1
    · intro hm
      have : c ∈ β'.filter (fun s => c <+: s) := mem_filter.2 ⟨hm, List.prefix_refl c⟩
      rw [← h] at this
      exact (mem_filter.1 this).1
  have hsub : subtree (truncPin S l β) c = subtree (truncPin S l β') c := by
    ext γ
    simp only [subtree, truncPin, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, key h.symm γ h3 h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, key h γ h3 h2⟩, h3⟩
  unfold Hrat postMsg ind occMsg
  rw [hsub]
  simp only [hmem]

lemma h4b_child_eq {u : List α} {i j : α} {x : List α} (hi : (u ++ [i]) <+: x)
    (hj : (u ++ [j]) <+: x) : i = j := by
  have h := List.prefix_of_prefix_length_le hi hj (by simp)
  have := h.eq_of_length (by simp)
  simpa using this


/-- **Independence of the two sides of an edge** (from the frozen `cfg_split`, else-branch): if the
parent of `c` is not a free site of `X`, the subtree of `c` is independent of the rest. -/
lemma h4b_forest_split (lam : List α → ℝ)
    (hsplit : ∀ (S : Finset (List α)) (v : List α)
      (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    (X : Finset (List α)) (c : List α) (hc : c ≠ [] → c.dropLast ∉ X)
    (f g : Finset (List α) → ℝ) :
    h4b_sw X lam (fun I => f (I \ subtree X c) * g (I ∩ subtree X c)) =
      h4b_sw (X \ subtree X c) lam f * h4b_sw (subtree X c) lam g := by
  unfold h4b_sw
  rw [hsplit X c (fun A B => f A * g B), sum_mul]
  refine sum_congr rfl fun I _ => ?_
  have hn : ¬ (c ≠ [] ∧ c.dropLast ∈ I.1) :=
    fun h => hc h.1 (mem_sdiff.1 (h4b_cfg_sub I h.2)).1
  rw [if_neg hn]
  simp only [mul_sum]
  exact sum_congr rfl fun J _ => by ring

/-- **The product law of the children** (heat.md (H3): "the independent product of the child
observation laws"), on the sub-forest of the children in `K`. -/
lemma h4b_prod_aux (lam : List α → ℝ)
    (hsplit : ∀ (S : Finset (List α)) (v : List α)
      (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    (S : Finset (List α)) (u : List α) (l : ℕ) (g : α → Finset (List α) → ℝ)
    (hg : ∀ i β β', β.filter (fun s => (u ++ [i]) <+: s) = β'.filter (fun s => (u ++ [i]) <+: s) →
      g i β = g i β')
    (K : Finset α) :
    h4b_sw (((subtree S u).erase u).filter (fun γ => ∃ i ∈ K, (u ++ [i]) <+: γ)) lam
        (fun J => ∏ i ∈ K, g i (lev l J)) =
      ∏ i ∈ K, h4b_sw (subtree S (u ++ [i])) lam (fun J => g i (lev l J)) := by
  induction K using Finset.induction_on with
  | empty =>
    have : ((subtree S u).erase u).filter (fun γ => ∃ i ∈ (∅ : Finset α), (u ++ [i]) <+: γ) = ∅ := by
      simp
    rw [this, h4b_sw_empty, prod_empty, prod_empty]
  | insert j K hj ih =>
    have hsub : subtree (((subtree S u).erase u).filter
        (fun γ => ∃ i ∈ insert j K, (u ++ [i]) <+: γ)) (u ++ [j]) = subtree S (u ++ [j]) := by
      ext γ
      simp only [subtree, mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨⟨-, h1, -⟩, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hlen := h2.length_le
        simp only [List.length_append, List.length_singleton] at hlen
        refine ⟨⟨⟨fun h => ?_, h1, (List.prefix_append u [j]).trans h2⟩,
          ⟨j, mem_insert_self j K, h2⟩⟩, h2⟩
        rw [h] at hlen
        omega
    have hrest : ((subtree S u).erase u).filter (fun γ => ∃ i ∈ insert j K, (u ++ [i]) <+: γ) \
        subtree S (u ++ [j]) = ((subtree S u).erase u).filter (fun γ => ∃ i ∈ K, (u ++ [i]) <+: γ) := by
      ext γ
      simp only [mem_sdiff, mem_filter, subtree]
      constructor
      · rintro ⟨⟨h1, ⟨i, hi, h2⟩⟩, h3⟩
        refine ⟨h1, i, ?_, h2⟩
        rcases mem_insert.1 hi with rfl | hi
        · exact absurd ⟨(mem_filter.1 (mem_erase.1 h1).2).1, h2⟩ h3
        · exact hi
      · rintro ⟨h1, ⟨i, hi, h2⟩⟩
        refine ⟨⟨h1, i, mem_insert_of_mem hi, h2⟩, fun h3 => ?_⟩
        have := h4b_child_eq h2 h3.2
        subst this
        exact hj hi
    have hc : (u ++ [j]) ≠ [] → (u ++ [j]).dropLast ∉
        ((subtree S u).erase u).filter (fun γ => ∃ i ∈ insert j K, (u ++ [i]) <+: γ) := by
      intro _ h
      rw [List.dropLast_concat] at h
      exact (mem_erase.1 (mem_filter.1 h).1).1 rfl
    have key := h4b_forest_split lam hsplit _ (u ++ [j]) hc
      (fun A => ∏ i ∈ K, g i (lev l A)) (fun B => g j (lev l B))
    rw [hsub, hrest, ih] at key
    rw [prod_insert hj, mul_comm, ← key]
    refine h4b_sw_congr _ lam fun I => ?_
    have hI := h4b_cfg_sub I
    have hIS : ∀ x ∈ I.1, x ∈ S := fun x hx =>
      (mem_filter.1 (mem_erase.1 (mem_filter.1 (hI hx)).1).2).1
    rw [prod_insert hj, mul_comm]
    congr 1
    · refine prod_congr rfl fun i hi => hg i _ _ ?_
      ext x
      simp only [lev, mem_filter, mem_sdiff, subtree]
      constructor
      · rintro ⟨⟨hx, hl⟩, hp⟩
        refine ⟨⟨⟨hx, fun h => ?_⟩, hl⟩, hp⟩
        have := h4b_child_eq hp h.2
        subst this
        exact hj hi
      · rintro ⟨⟨⟨hx, -⟩, hl⟩, hp⟩
        exact ⟨⟨hx, hl⟩, hp⟩
    · refine hg j _ _ ?_
      ext x
      simp only [lev, mem_filter, mem_inter, subtree]
      constructor
      · rintro ⟨⟨hx, hl⟩, hp⟩
        exact ⟨⟨⟨hx, hIS x hx, hp⟩, hl⟩, hp⟩
      · rintro ⟨⟨⟨hx, -⟩, hl⟩, hp⟩
        exact ⟨⟨hx, hl⟩, hp⟩

lemma h4b_W_univ (S : Finset (List α)) (u : List α) :
    ((subtree S u).erase u).filter (fun γ => ∃ i ∈ (univ : Finset α), (u ++ [i]) <+: γ) =
      (subtree S u).erase u := by
  refine filter_true_of_mem fun γ hγ => ?_
  rw [mem_erase, subtree, mem_filter] at hγ
  obtain ⟨hne, -, t, rfl⟩ := hγ
  cases t with
  | nil => simp at hne
  | cons a t => exact ⟨a, mem_univ _, ⟨t, by simp⟩⟩

/-- **Product of the child expectations** under the law of `T_u ∖ {u}`. -/
lemma h4b_prodE (lam : List α → ℝ)
    (hsplit : ∀ (S : Finset (List α)) (v : List α)
      (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    (S : Finset (List α)) (u : List α) (l : ℕ) (g : α → Finset (List α) → ℝ)
    (hg : ∀ i β β', β.filter (fun s => (u ++ [i]) <+: s) = β'.filter (fun s => (u ++ [i]) <+: s) →
      g i β = g i β') :
    hcE ((subtree S u).erase u) lam (fun J => ∏ i, g i (lev l J)) =
      ∏ i, hcE (subtree S (u ++ [i])) lam (fun J => g i (lev l J)) := by
  have h1 := h4b_prod_aux lam hsplit S u l g hg univ
  have h2 := h4b_prod_aux lam hsplit S u l (fun _ _ => 1) (fun _ _ _ _ => rfl) univ
  rw [h4b_W_univ] at h1 h2
  simp only [prod_const_one] at h2
  rw [h4b_hcE_eq, h1, h2, ← prod_div_distrib]
  exact prod_congr rfl fun i _ => (h4b_hcE_eq _ _ _).symm


/-! ### The variance recursion (heat.md (H4), second bound: "by (H3) the variance equals
`p_v²E_⊗[H_v(∏_iH_i−1)²]` … use the first bound and independence") -/

/-- `V_c = E_c(H_c − 1)²` under the descendant law of `c` (predecessor vacant). -/
def h4b_V (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (c : List α) : ℝ :=
  hcE (subtree S c) lam (fun J => (Hrat S lam l (lev l J) c - 1) ^ 2)

lemma h4b_V_nonneg {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (l : ℕ) (c : List α) : 0 ≤ h4b_V S lam l c :=
  h4b_hcE_nonneg (h4b_sub_nonneg hlam c) fun _ => sq_nonneg _

lemma h4b_V_not_mem (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) {c : List α}
    (hc : c ∉ S) : h4b_V S lam l c = 0 := by
  unfold h4b_V
  have : hcE (subtree S c) lam (fun J => (Hrat S lam l (lev l J) c - 1) ^ 2) =
      hcE (subtree S c) lam (fun _ => 0) :=
    h4b_hcE_congr _ lam fun I => by
      have hβ : lev l I.1 ⊆ S := (filter_subset _ _).trans ((h4b_cfg_sub I).trans (filter_subset _ _))
      rw [h4b_Hrat_not_mem S lam l hc hβ]
      ring
  rw [this]
  unfold hcE
  simp

/-- "Under the original descendant law, `E H_v = 1`." -/
lemma h4b_EH {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ)
    (c : List α) (hc : c.length ≤ l) :
    hcE (subtree S c) lam (fun J => Hrat S lam l (lev l J) c) = 1 := by
  have := h4b_density S lam hlam l c hc (fun _ => 1)
  simp only [mul_one] at this
  rw [this, h4b_hcE_const (h4b_erase_nonneg hlam c)]

lemma h4b_EH2 {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ)
    (c : List α) (hc : c.length ≤ l) :
    hcE (subtree S c) lam (fun J => Hrat S lam l (lev l J) c ^ 2) = 1 + h4b_V S lam l c := by
  unfold h4b_V
  have e : hcE (subtree S c) lam (fun J => (Hrat S lam l (lev l J) c - 1) ^ 2) =
      hcE (subtree S c) lam
        (fun J => (Hrat S lam l (lev l J) c ^ 2 - 2 * Hrat S lam l (lev l J) c) + 1) :=
    h4b_hcE_congr _ lam fun I => by ring
  rw [e, h4b_hcE_add, h4b_hcE_sub, h4b_hcE_smul, h4b_EH hlam l c hc,
    h4b_hcE_const (h4b_sub_nonneg hlam c)]
  ring

/-- **The variance recursion.** At a free vertex `u` above the level, with `M` an upper bound of
`H_u`: `V_u ≤ p_u² M (∏ᵢ(1 + V_{ui}) − 1)`. -/
lemma h4b_step (lam : List α → ℝ)
    (hsplit : ∀ (S : Finset (List α)) (v : List α)
      (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    (S : Finset (List α)) (hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ) (u : List α)
    (hul : u.length < l)
    (hh3 : ∀ β ⊆ level S l, Hrat S lam l β u =
      1 / (1 - occMsg S lam u + occMsg S lam u * ∏ i, Hrat S lam l β (u ++ [i])))
    (M : ℝ) (hM : ∀ β ⊆ level S l, Hrat S lam l β u ≤ M) :
    h4b_V S lam l u ≤ occMsg S lam u ^ 2 * M * (∏ i, (1 + h4b_V S lam l (u ++ [i])) - 1) := by
  have hW := h4b_erase_nonneg hlam u
  have hp0 := h4b_occ_nonneg hlam u
  have hq := h4b_q_pos S lam hlam u
  have hcl : ∀ i : α, (u ++ [i]).length ≤ l := fun i => by simp; omega
  have hβW : ∀ I : Cfg ((subtree S u).erase u), lev l I.1 ⊆ level S l := fun I =>
    h4b_lev_sub ((h4b_cfg_sub I).trans ((erase_subset _ _).trans (filter_subset _ _))) l
  have e1 : h4b_V S lam l u =
      hcE ((subtree S u).erase u) lam (fun J => Hrat S lam l (lev l J) u) - 1 := by
    have hd := h4b_density S lam hlam l u hul.le (fun β => Hrat S lam l β u - 2)
    unfold h4b_V
    calc hcE (subtree S u) lam (fun J => (Hrat S lam l (lev l J) u - 1) ^ 2)
        = hcE (subtree S u) lam
            (fun J => Hrat S lam l (lev l J) u * (Hrat S lam l (lev l J) u - 2) + 1) :=
          h4b_hcE_congr _ lam fun I => by ring
      _ = hcE (subtree S u) lam
            (fun J => Hrat S lam l (lev l J) u * (Hrat S lam l (lev l J) u - 2)) + 1 := by
          rw [h4b_hcE_add, h4b_hcE_const (h4b_sub_nonneg hlam u)]
      _ = hcE ((subtree S u).erase u) lam (fun J => Hrat S lam l (lev l J) u - 2) + 1 := by
          rw [hd]
      _ = _ := by rw [h4b_hcE_sub, h4b_hcE_const hW]; ring
  have hpt : ∀ I : Cfg ((subtree S u).erase u),
      Hrat S lam l (lev l I.1) u - 1 =
        -occMsg S lam u * (∏ i, Hrat S lam l (lev l I.1) (u ++ [i]) - 1) +
          occMsg S lam u ^ 2 * ((∏ i, Hrat S lam l (lev l I.1) (u ++ [i]) - 1) ^ 2 *
            Hrat S lam l (lev l I.1) u) := by
    intro I
    have hX0 : 0 ≤ ∏ i, Hrat S lam l (lev l I.1) (u ++ [i]) :=
      prod_nonneg fun i _ => h4b_Hrat_nonneg hlam l _ _
    have hD : 0 < 1 - occMsg S lam u + occMsg S lam u * ∏ i, Hrat S lam l (lev l I.1) (u ++ [i]) := by
      have := mul_nonneg hp0 hX0
      linarith
    rw [hh3 _ (hβW I)]
    field_simp [hD.ne']
    ring
  have hX1 : hcE ((subtree S u).erase u) lam
      (fun J => ∏ i, Hrat S lam l (lev l J) (u ++ [i])) = 1 := by
    rw [h4b_prodE lam hsplit S u l (fun i β => Hrat S lam l β (u ++ [i]))
      (fun i β β' h => h4b_Hrat_local S lam l _ h)]
    exact prod_eq_one fun i _ => h4b_EH hlam l _ (hcl i)
  have hXsq : hcE ((subtree S u).erase u) lam
      (fun J => (∏ i, Hrat S lam l (lev l J) (u ++ [i]) - 1) ^ 2) =
        ∏ i, (1 + h4b_V S lam l (u ++ [i])) - 1 := by
    have hP := h4b_prodE lam hsplit S u l (fun i β => Hrat S lam l β (u ++ [i]) ^ 2)
      (fun i β β' h => by rw [h4b_Hrat_local S lam l _ h])
    calc hcE ((subtree S u).erase u) lam
          (fun J => (∏ i, Hrat S lam l (lev l J) (u ++ [i]) - 1) ^ 2)
        = hcE ((subtree S u).erase u) lam
            (fun J => (∏ i, Hrat S lam l (lev l J) (u ++ [i]) ^ 2 -
              2 * ∏ i, Hrat S lam l (lev l J) (u ++ [i])) + 1) :=
          h4b_hcE_congr _ lam fun I => by rw [prod_pow]; ring
      _ = (∏ i, hcE (subtree S (u ++ [i])) lam
            (fun J => Hrat S lam l (lev l J) (u ++ [i]) ^ 2)) - 2 * 1 + 1 := by
          rw [h4b_hcE_add, h4b_hcE_sub, h4b_hcE_smul, hX1, h4b_hcE_const hW, hP]
      _ = _ := by
          rw [prod_congr rfl fun i _ => h4b_EH2 hlam l _ (hcl i)]
          ring
  calc h4b_V S lam l u
      = hcE ((subtree S u).erase u) lam (fun J => Hrat S lam l (lev l J) u) - 1 := e1
    _ = hcE ((subtree S u).erase u) lam (fun J => Hrat S lam l (lev l J) u - 1) := by
        rw [h4b_hcE_sub, h4b_hcE_const hW]
    _ = hcE ((subtree S u).erase u) lam (fun J =>
          -occMsg S lam u * (∏ i, Hrat S lam l (lev l J) (u ++ [i]) - 1) +
          occMsg S lam u ^ 2 * ((∏ i, Hrat S lam l (lev l J) (u ++ [i]) - 1) ^ 2 *
            Hrat S lam l (lev l J) u)) := h4b_hcE_congr _ lam hpt
    _ = -occMsg S lam u * (hcE ((subtree S u).erase u) lam
            (fun J => ∏ i, Hrat S lam l (lev l J) (u ++ [i])) - 1) +
          occMsg S lam u ^ 2 * hcE ((subtree S u).erase u) lam
            (fun J => (∏ i, Hrat S lam l (lev l J) (u ++ [i]) - 1) ^ 2 *
              Hrat S lam l (lev l J) u) := by
        rw [h4b_hcE_add, h4b_hcE_smul, h4b_hcE_smul, h4b_hcE_sub, h4b_hcE_const hW]
    _ = occMsg S lam u ^ 2 * hcE ((subtree S u).erase u) lam
            (fun J => (∏ i, Hrat S lam l (lev l J) (u ++ [i]) - 1) ^ 2 *
              Hrat S lam l (lev l J) u) := by
        rw [hX1]; ring
    _ ≤ occMsg S lam u ^ 2 * (M * hcE ((subtree S u).erase u) lam
            (fun J => (∏ i, Hrat S lam l (lev l J) (u ++ [i]) - 1) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [← h4b_hcE_smul]
        exact h4b_hcE_mono hW fun I => by
          rw [mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM _ (hβW I)) (sq_nonneg _)
    _ = _ := by rw [hXsq]; ring


/-! ### Scalar inequalities for the iteration -/

lemma h4b_one_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    1 ≤ ∏ i ∈ s, (1 + x i) := by
  calc (1 : ℝ) = ∏ i ∈ s, (1 : ℝ) := prod_const_one.symm
    _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => by linarith [hx i])

lemma h4b_prod_crude {ι : Type*} (s : Finset ι) (x : ι → ℝ) (a : ℝ) (hx : ∀ i, 0 ≤ x i)
    (hxa : ∀ i, x i ≤ a) : ∏ i ∈ s, (1 + x i) ≤ (1 + a) ^ s.card := by
  calc ∏ i ∈ s, (1 + x i) ≤ ∏ _i ∈ s, (1 + a) :=
        prod_le_prod₀ (fun i _ => by linarith [hx i]) (fun i _ => by linarith [hxa i])
    _ = (1 + a) ^ s.card := prod_const _

/-- `∏(1+xᵢ) − 1 ≤ (5/4)Σxᵢ` when `Σxᵢ ≤ 1/8` ("`(1+o(1))Σ`"). -/
lemma h4b_prod_sub_one_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i ∈ s, x i ≤ 1 / 8) : ∏ i ∈ s, (1 + x i) - 1 ≤ 5 / 4 * ∑ i ∈ s, x i := by
  have ht0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
  have h1 : ∏ i ∈ s, (1 + x i) ≤ Real.exp (∑ i ∈ s, x i) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => by linarith [hx i])
      (fun i _ => by linarith [Real.add_one_le_exp (x i)])
  have h2 : Real.exp (∑ i ∈ s, x i) - 1 ≤ (∑ i ∈ s, x i) * Real.exp (∑ i ∈ s, x i) := by
    have h := Real.add_one_le_exp (-∑ i ∈ s, x i)
    have he : Real.exp (-∑ i ∈ s, x i) * Real.exp (∑ i ∈ s, x i) = 1 := by
      rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right h (Real.exp_pos (∑ i ∈ s, x i)).le
    rw [he] at this
    nlinarith
  have h3 : Real.exp (∑ i ∈ s, x i) ≤ 5 / 4 := by
    have habs : |∑ i ∈ s, x i| ≤ 1 := by rw [abs_of_nonneg ht0]; linarith
    have := Real.abs_exp_sub_one_le habs
    rw [abs_of_nonneg ht0] at this
    have := le_abs_self (Real.exp (∑ i ∈ s, x i) - 1)
    linarith
  nlinarith

lemma h4b_pow_le (n m : ℕ) : (3 / 4 : ℝ) ^ (n - m) ≤ (4 / 3) ^ m * (3 / 4) ^ n := by
  have h : (3 / 4 : ℝ) ^ (n - m) * (3 / 4) ^ m ≤ (3 / 4) ^ n := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc (3 / 4 : ℝ) ^ (n - m) = (3 / 4) ^ (n - m) * (3 / 4) ^ m * (4 / 3) ^ m := by
        rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ (3 / 4) ^ n * (4 / 3) ^ m := by gcongr
    _ = _ := mul_comm _ _

end Helpers

/-- **(H4), second bound** (node `h4b`; verbatim restatement of the frozen statement), from the
frozen statements `h3`, `h4a`, `c5_msg`, `cfg_split` (hypotheses `H_h3`, `H_h4a`, `H_c5_msg`,
`H_cfg_split`, at `α : Type`). heat.md (H4): "`E(H_v−1)²≤Ce^{−ch}` … For the second, by (H3) the
variance equals `p_v²E_⊗[H_v(∏_iH_i−1)²]`. Divide by `p_v` and use the first bound and
independence. As `h→∞` the result is bounded by `(1+o(1))Σ_ip_vp_i max_iE(H_i−1)²/p_i`. By (C5)
the sum of `p_vp_i` is at most `1/d` on noninitial rows." The expectation is under the descendant
law of `v` (predecessor vacant), with `h = l − |v|`. -/
theorem h4b
    (H_h3 : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ (l : ℕ) (β : Finset (List α)),
      β ⊆ level S l → ∀ (v : List α), v ∈ S → v.length < l →
      Hrat S lam l β v =
        1 / (1 - occMsg S lam v + occMsg S lam v * ∏ i, Hrat S lam l β (v ++ [i])))
    (H_h4a : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
        (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (β : Finset (List α)),
          β ⊆ level S l → ∀ v ∈ S, v.length ≤ l →
            |Hrat S lam l β v - 1| ≤ C / Real.sqrt (1 + ((l - v.length : ℕ) : ℝ)))
    (H_c5_msg : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 0 < b → b ≤ ρ →
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam →
            (∀ v : List α, v ≠ [] → (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam v i) ^ b ≤ 1) ∧
            ((d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b ≤
              ((d : ℝ) + 1) * (d : ℝ) ^ b))
    (H_cfg_split : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ), ∀ v ∈ S, v.length ≤ l →
        hcE (subtree S v) lam (fun J => (Hrat S lam l (lev l J) v - 1) ^ 2) ≤
          C * Real.exp (-(c * ((l - v.length : ℕ) : ℝ))) := by
  obtain ⟨Ca, hCa, HCa⟩ := H_h4a hd hlo
  obtain ⟨ρ, hρ, H5⟩ := H_c5_msg hd hlo
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℕ, h₁ = ⌈64 * Ca ^ 2 + 8 * ((d : ℝ) + 1) * Ca ^ 2⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀def⟩ : ∃ B₀ : ℝ, B₀ = (1 + Ca) * ((1 + Ca ^ 2) ^ (d + 1) - 1) := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B₀ := by
    have : (1 : ℝ) ≤ (1 + Ca ^ 2) ^ (d + 1) := one_le_pow₀ (by nlinarith)
    rw [hB₀def]
    exact mul_nonneg (by linarith) (by linarith)
  have hh₁R : 64 * Ca ^ 2 + 8 * ((d : ℝ) + 1) * Ca ^ 2 + 1 ≤ (h₁ : ℝ) := by
    rw [hh₁]
    push_cast
    linarith [Nat.le_ceil (64 * Ca ^ 2 + 8 * ((d : ℝ) + 1) * Ca ^ 2)]
  have hh₁1 : 1 ≤ h₁ := by rw [hh₁]; omega
  have hC0 : 0 ≤ Ca ^ 2 + 2 * ((d : ℝ) + 1) * B₀ * (4 / 3) ^ (h₁ + 1) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hB₀) (by positivity))
  refine ⟨Ca ^ 2 + 2 * ((d : ℝ) + 1) * B₀ * (4 / 3) ^ (h₁ + 1), Real.log (4 / 3), hC0,
    Real.log_pos (by norm_num), ?_⟩
  intro α _ _ S lam hT l v hv hvl
  have hlam : ∀ v ∈ S, 0 ≤ lam v := fun v hv => hlo.le.trans (hT.lam_lo v hv)
  have hcard : (Fintype.card α : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hT.card_le
  -- (H4), first bound, squared: `V_c ≤ C²/(1+h_c)`
  have hVle : ∀ c : List α, c.length ≤ l →
      h4b_V S lam l c ≤ Ca ^ 2 / (1 + ((l - c.length : ℕ) : ℝ)) := by
    intro c hc
    by_cases hcS : c ∈ S
    · unfold h4b_V
      apply h4b_hcE_le_const (h4b_sub_nonneg hlam c)
      intro I
      have hβ : lev l I.1 ⊆ level S l := h4b_lev_sub ((h4b_cfg_sub I).trans (filter_subset _ _)) l
      have h := HCa α S lam hT l (lev l I.1) hβ c hcS hc
      have hx : (0 : ℝ) < 1 + ((l - c.length : ℕ) : ℝ) := by positivity
      calc (Hrat S lam l (lev l I.1) c - 1) ^ 2 = |Hrat S lam l (lev l I.1) c - 1| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (Ca / Real.sqrt (1 + ((l - c.length : ℕ) : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := by rw [div_pow, Real.sq_sqrt hx.le]
    · rw [h4b_V_not_mem S lam l hcS]
      positivity
  have hMb : ∀ u ∈ S, u.length ≤ l → ∀ β ⊆ level S l,
      Hrat S lam l β u ≤ 1 + Ca / Real.sqrt (1 + ((l - u.length : ℕ) : ℝ)) := by
    intro u hu hul β hβ
    have h := HCa α S lam hT l β hβ u hu hul
    linarith [le_abs_self (Hrat S lam l β u - 1)]
  -- (C5) at `b = 2`: `Σᵢ p_u p_{ui} ≤ 1/d` on noninitial rows
  have hrow : ∀ u : List α, u ≠ [] →
      occMsg S lam u * ∑ i, occMsg S lam (u ++ [i]) ≤ (d : ℝ)⁻¹ := by
    intro u hu
    have h := (H5 2 two_pos hρ.le α S lam hT).1 u hu
    have e : ∀ i, ((d : ℝ) * msgRow S lam u i) ^ (2 : ℝ) =
        (d : ℝ) ^ 2 * (occMsg S lam u * occMsg S lam (u ++ [i])) := by
      intro i
      rw [Real.rpow_two, mul_pow, msgRow,
        Real.sq_sqrt (mul_nonneg (h4b_occ_nonneg hlam _) (h4b_occ_nonneg hlam _))]
    rw [sum_congr rfl fun i _ => e i, ← mul_sum, ← mul_sum] at h
    have hd0 : (0 : ℝ) < d := by linarith
    have e2 : (d : ℝ)⁻¹ * ((d : ℝ) ^ 2 * (occMsg S lam u * ∑ i, occMsg S lam (u ++ [i]))) =
        d * (occMsg S lam u * ∑ i, occMsg S lam (u ++ [i])) := by
      field_simp
    rw [e2] at h
    calc occMsg S lam u * ∑ i, occMsg S lam (u ++ [i])
        = (d * (occMsg S lam u * ∑ i, occMsg S lam (u ++ [i]))) * (d : ℝ)⁻¹ := by
          field_simp
      _ ≤ 1 * (d : ℝ)⁻¹ := by gcongr
      _ = (d : ℝ)⁻¹ := one_mul _
  -- the crude bound at bounded heights (and at the root)
  have crude : ∀ u ∈ S, u.length < l → h4b_V S lam l u ≤ occMsg S lam u * B₀ := by
    intro u hu hul
    have hstep := h4b_step lam (fun X c F => H_cfg_split X lam c F) S hlam l u hul
      (fun β hβ => H_h3 S lam hlam l β hβ u hu hul) _ (hMb u hu hul.le)
    have hVi : ∀ i, h4b_V S lam l (u ++ [i]) ≤ Ca ^ 2 := fun i =>
      (hVle _ (by simp; omega)).trans (div_le_self (sq_nonneg _) (by
        have : (0 : ℝ) ≤ ((l - (u ++ [i]).length : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith))
    have hP1 := h4b_one_le_prod univ (fun i => h4b_V S lam l (u ++ [i]))
      (fun i => h4b_V_nonneg hlam l _)
    have hP2 : ∏ i, (1 + h4b_V S lam l (u ++ [i])) ≤ (1 + Ca ^ 2) ^ (d + 1) := by
      refine (h4b_prod_crude univ _ _ (fun i => h4b_V_nonneg hlam l _) hVi).trans ?_
      rw [card_univ]
      exact pow_le_pow_right₀ (by nlinarith) hT.card_le
    have hsq1 : 1 ≤ Real.sqrt (1 + ((l - u.length : ℕ) : ℝ)) := by
      have := Nat.cast_nonneg (α := ℝ) (l - u.length)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    have hM1 : 0 ≤ Ca / Real.sqrt (1 + ((l - u.length : ℕ) : ℝ)) :=
      div_nonneg hCa (Real.sqrt_nonneg _)
    have hM2 : Ca / Real.sqrt (1 + ((l - u.length : ℕ) : ℝ)) ≤ Ca := div_le_self hCa hsq1
    have hp0 := h4b_occ_nonneg hlam u
    have hp1 := h4b_occ_le_one hlam u
    calc h4b_V S lam l u
        ≤ occMsg S lam u ^ 2 * (1 + Ca / Real.sqrt (1 + ((l - u.length : ℕ) : ℝ))) *
            (∏ i, (1 + h4b_V S lam l (u ++ [i])) - 1) := hstep
      _ ≤ occMsg S lam u * (1 + Ca) * ((1 + Ca ^ 2) ^ (d + 1) - 1) := by
          apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
          apply mul_le_mul (by nlinarith) (by linarith) (by linarith) hp0
      _ = occMsg S lam u * B₀ := by rw [hB₀def]; ring
  -- the decay step at large heights
  have decay : ∀ u ∈ S, ∀ k : ℕ, u.length + (k + 1) = l → h₁ ≤ k → ∀ Bk : ℝ, 0 ≤ Bk →
      (∀ i, h4b_V S lam l (u ++ [i]) ≤ occMsg S lam (u ++ [i]) * Bk) →
      h4b_V S lam l u ≤ 45 / 32 * (occMsg S lam u ^ 2 * (Bk * ∑ i, occMsg S lam (u ++ [i]))) := by
    intro u hu k hk hk1 Bk hBk hch
    have hul : u.length < l := by omega
    have hstep := h4b_step lam (fun X c F => H_cfg_split X lam c F) S hlam l u hul
      (fun β hβ => H_h3 S lam hlam l β hβ u hu hul) _ (hMb u hu hul.le)
    have hlk : l - u.length = k + 1 := by omega
    have hkR : (h₁ : ℝ) ≤ k := by exact_mod_cast hk1
    have hs0 : 0 ≤ ∑ i, h4b_V S lam l (u ++ [i]) := sum_nonneg fun i _ => h4b_V_nonneg hlam l _
    have hVi : ∀ i, h4b_V S lam l (u ++ [i]) ≤ Ca ^ 2 / (1 + (k : ℝ)) := by
      intro i
      have := hVle (u ++ [i]) (by simp; omega)
      have e : l - (u ++ [i]).length = k := by simp; omega
      rwa [e] at this
    have hs8 : ∑ i, h4b_V S lam l (u ++ [i]) ≤ 1 / 8 := by
      calc ∑ i, h4b_V S lam l (u ++ [i]) ≤ ∑ _i : α, Ca ^ 2 / (1 + (k : ℝ)) :=
            sum_le_sum fun i _ => hVi i
        _ = (Fintype.card α : ℝ) * (Ca ^ 2 / (1 + (k : ℝ))) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ ((d : ℝ) + 1) * (Ca ^ 2 / (1 + (k : ℝ))) := by gcongr
        _ ≤ 1 / 8 := by
            rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
            nlinarith [sq_nonneg Ca]
    have hprod := h4b_prod_sub_one_le univ (fun i => h4b_V S lam l (u ++ [i]))
      (fun i => h4b_V_nonneg hlam l _) hs8
    have hP1 := h4b_one_le_prod univ (fun i => h4b_V S lam l (u ++ [i]))
      (fun i => h4b_V_nonneg hlam l _)
    have hM : 1 + Ca / Real.sqrt (1 + ((l - u.length : ℕ) : ℝ)) ≤ 9 / 8 := by
      rw [hlk]
      push_cast
      have hx : 0 < Real.sqrt (1 + ((k : ℝ) + 1)) := Real.sqrt_pos.2 (by positivity)
      have h8 : 8 * Ca ≤ Real.sqrt (1 + ((k : ℝ) + 1)) := by
        rw [show 8 * Ca = Real.sqrt ((8 * Ca) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Ca])
      have : Ca / Real.sqrt (1 + ((k : ℝ) + 1)) ≤ 1 / 8 := by
        rw [div_le_iff₀ hx]
        linarith
      linarith
    have hsB : ∑ i, h4b_V S lam l (u ++ [i]) ≤ Bk * ∑ i, occMsg S lam (u ++ [i]) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by rw [mul_comm]; exact hch i
    have hp0 := h4b_occ_nonneg hlam u
    calc h4b_V S lam l u
        ≤ occMsg S lam u ^ 2 * (1 + Ca / Real.sqrt (1 + ((l - u.length : ℕ) : ℝ))) *
            (∏ i, (1 + h4b_V S lam l (u ++ [i])) - 1) := hstep
      _ ≤ occMsg S lam u ^ 2 * (9 / 8) * (5 / 4 * ∑ i, h4b_V S lam l (u ++ [i])) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM (sq_nonneg _)) hprod (by linarith)
            (by positivity)
      _ ≤ occMsg S lam u ^ 2 * (9 / 8) * (5 / 4 * (Bk * ∑ i, occMsg S lam (u ++ [i]))) := by
          gcongr
      _ = _ := by ring
  -- the decay along noninitial vertices
  have key : ∀ h : ℕ, 1 ≤ h → ∀ u ∈ S, u ≠ [] → u.length + h = l →
      h4b_V S lam l u ≤ occMsg S lam u * (B₀ * (3 / 4) ^ (h - h₁)) := by
    intro h
    induction h with
    | zero => intro h; omega
    | succ k ih =>
      intro _ u hu hu0 hul
      by_cases hk : k + 1 ≤ h₁
      · have : k + 1 - h₁ = 0 := by omega
        rw [this, pow_zero, mul_one]
        exact crude u hu (by omega)
      · have hk1 : h₁ ≤ k := by omega
        have hk0 : 1 ≤ k := by omega
        have hBk : 0 ≤ B₀ * (3 / 4 : ℝ) ^ (k - h₁) := mul_nonneg hB₀ (by positivity)
        have hch : ∀ i, h4b_V S lam l (u ++ [i]) ≤
            occMsg S lam (u ++ [i]) * (B₀ * (3 / 4) ^ (k - h₁)) := by
          intro i
          by_cases hci : u ++ [i] ∈ S
          · exact ih hk0 (u ++ [i]) hci (by simp) (by simp; omega)
          · rw [h4b_V_not_mem S lam l hci]
            exact mul_nonneg (h4b_occ_nonneg hlam _) hBk
        have hdec := decay u hu k hul hk1 _ hBk hch
        have hr := hrow u hu0
        have hp0 := h4b_occ_nonneg hlam u
        have e : k + 1 - h₁ = (k - h₁) + 1 := by omega
        have hdi : (d : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        rw [e, pow_succ]
        calc h4b_V S lam l u
            ≤ 45 / 32 * (occMsg S lam u ^ 2 * (B₀ * (3 / 4) ^ (k - h₁) *
                ∑ i, occMsg S lam (u ++ [i]))) := hdec
          _ = 45 / 32 * (B₀ * (3 / 4) ^ (k - h₁)) * occMsg S lam u *
                (occMsg S lam u * ∑ i, occMsg S lam (u ++ [i])) := by ring
          _ ≤ 45 / 32 * (B₀ * (3 / 4) ^ (k - h₁)) * occMsg S lam u * (1 / 2) := by
              apply mul_le_mul_of_nonneg_left (hr.trans hdi)
              exact mul_nonneg (mul_nonneg (by norm_num) hBk) hp0
          _ ≤ occMsg S lam u * (B₀ * ((3 / 4) ^ (k - h₁) * (3 / 4))) := by
              have := mul_nonneg hBk hp0
              nlinarith
  -- assembly
  have hexp : Real.exp (-(Real.log (4 / 3) * ((l - v.length : ℕ) : ℝ))) =
      (3 / 4 : ℝ) ^ (l - v.length) := by
    rw [show Real.log (4 / 3) * ((l - v.length : ℕ) : ℝ) =
        ((l - v.length : ℕ) : ℝ) * Real.log (4 / 3) by ring, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by norm_num), ← inv_pow]
    norm_num
  show h4b_V S lam l v ≤ _
  rw [hexp]
  have hQ : (1 : ℝ) ≤ (4 / 3) ^ h₁ := one_le_pow₀ (by norm_num)
  have ht : (0 : ℝ) ≤ (3 / 4) ^ (l - v.length) := by positivity
  have hBQ : 0 ≤ B₀ * (4 / 3) ^ h₁ * (3 / 4) ^ (l - v.length) :=
    mul_nonneg (mul_nonneg hB₀ (by positivity)) ht
  have hfin1 : B₀ * (4 / 3) ^ h₁ * (3 / 4) ^ (l - v.length) ≤
      (Ca ^ 2 + 2 * ((d : ℝ) + 1) * B₀ * (4 / 3) ^ (h₁ + 1)) * (3 / 4) ^ (l - v.length) := by
    rw [pow_succ (4 / 3 : ℝ) h₁]
    have h1 := mul_nonneg (sq_nonneg Ca) ht
    have h2 : 0 ≤ (2 * ((d : ℝ) + 1) * (4 / 3) - 1) * (B₀ * (4 / 3) ^ h₁ * (3 / 4) ^ (l - v.length)) :=
      mul_nonneg (by linarith) hBQ
    linarith
  have hfin2 : ∀ n : ℕ, B₀ * (3 / 4) ^ (n - h₁) ≤ B₀ * (4 / 3) ^ h₁ * (3 / 4) ^ n := fun n => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4b_pow_le n h₁) hB₀
  rcases Nat.eq_zero_or_pos (l - v.length) with h0 | hpos
  · have := hVle v hvl
    rw [h0] at this ⊢
    simp only [Nat.cast_zero, add_zero, div_one, pow_zero, mul_one] at this ⊢
    have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1)) hB₀)
      (by positivity : (0 : ℝ) ≤ (4 / 3) ^ (h₁ + 1))
    linarith
  · by_cases hv0 : v = []
    · by_cases hsm : l - v.length ≤ h₁
      · have hc := crude v hv (by omega)
        have hp1 := h4b_occ_le_one hlam v
        have hp0 := h4b_occ_nonneg hlam v
        have e : l - v.length - h₁ = 0 := by omega
        have := hfin2 (l - v.length)
        rw [e, pow_zero, mul_one] at this
        calc h4b_V S lam l v ≤ occMsg S lam v * B₀ := hc
          _ ≤ B₀ := mul_le_of_le_one_left hB₀ hp1
          _ ≤ _ := this.trans hfin1
      · -- the root at a large height: one initial row
        have hk1 : h₁ ≤ l - v.length - 1 := by omega
        have hBk : 0 ≤ B₀ * (3 / 4 : ℝ) ^ (l - v.length - 1 - h₁) := mul_nonneg hB₀ (by positivity)
        have hch : ∀ i, h4b_V S lam l (v ++ [i]) ≤
            occMsg S lam (v ++ [i]) * (B₀ * (3 / 4) ^ (l - v.length - 1 - h₁)) := by
          intro i
          by_cases hci : v ++ [i] ∈ S
          · exact key _ (by omega) (v ++ [i]) hci (by simp) (by simp; omega)
          · rw [h4b_V_not_mem S lam l hci]
            exact mul_nonneg (h4b_occ_nonneg hlam _) hBk
        have hdec := decay v hv (l - v.length - 1) (by omega) hk1 _ hBk hch
        have hp1 := h4b_occ_le_one hlam v
        have hp0 := h4b_occ_nonneg hlam v
        have hsum : ∑ i, occMsg S lam (v ++ [i]) ≤ (d : ℝ) + 1 := by
          calc ∑ i, occMsg S lam (v ++ [i]) ≤ ∑ _i : α, (1 : ℝ) :=
                sum_le_sum fun i _ => h4b_occ_le_one hlam _
            _ = (Fintype.card α : ℝ) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
            _ ≤ _ := hcard
        have hsum0 : 0 ≤ ∑ i, occMsg S lam (v ++ [i]) :=
          sum_nonneg fun i _ => h4b_occ_nonneg hlam _
        have hpw := h4b_pow_le (l - v.length - 1) h₁
        have hpw2 : (3 / 4 : ℝ) ^ (l - v.length - 1) = 4 / 3 * (3 / 4) ^ (l - v.length) := by
          have : l - v.length = (l - v.length - 1) + 1 := by omega
          rw [this, pow_succ]
          simp only [Nat.add_sub_cancel]
          ring
        rw [hpw2] at hpw
        have hBk2 : B₀ * (3 / 4 : ℝ) ^ (l - v.length - 1 - h₁) ≤
            B₀ * (4 / 3) ^ (h₁ + 1) * (3 / 4) ^ (l - v.length) := by
          calc B₀ * (3 / 4 : ℝ) ^ (l - v.length - 1 - h₁)
              ≤ B₀ * ((4 / 3) ^ h₁ * (4 / 3 * (3 / 4) ^ (l - v.length))) :=
                mul_le_mul_of_nonneg_left hpw hB₀
            _ = _ := by rw [pow_succ]; ring
        have hX : occMsg S lam v ^ 2 * (B₀ * (3 / 4) ^ (l - v.length - 1 - h₁) *
            ∑ i, occMsg S lam (v ++ [i])) ≤
            ((d : ℝ) + 1) * (B₀ * (4 / 3) ^ (h₁ + 1) * (3 / 4) ^ (l - v.length)) := by
          have hp2 : occMsg S lam v ^ 2 ≤ 1 := by nlinarith
          calc occMsg S lam v ^ 2 * (B₀ * (3 / 4) ^ (l - v.length - 1 - h₁) *
                ∑ i, occMsg S lam (v ++ [i]))
              ≤ 1 * (B₀ * (3 / 4) ^ (l - v.length - 1 - h₁) * ((d : ℝ) + 1)) := by
                apply mul_le_mul hp2 (mul_le_mul_of_nonneg_left hsum hBk)
                  (mul_nonneg hBk hsum0) zero_le_one
            _ ≤ ((d : ℝ) + 1) * (B₀ * (4 / 3) ^ (h₁ + 1) * (3 / 4) ^ (l - v.length)) := by
                rw [one_mul, mul_comm]
                exact mul_le_mul_of_nonneg_left hBk2 (by positivity)
        have hB2 : 0 ≤ B₀ * (4 / 3) ^ (h₁ + 1) * (3 / 4 : ℝ) ^ (l - v.length) :=
          mul_nonneg (mul_nonneg hB₀ (by positivity)) ht
        have := mul_nonneg (sq_nonneg Ca) ht
        calc h4b_V S lam l v ≤ 45 / 32 * (occMsg S lam v ^ 2 *
              (B₀ * (3 / 4) ^ (l - v.length - 1 - h₁) * ∑ i, occMsg S lam (v ++ [i]))) := hdec
          _ ≤ 45 / 32 * (((d : ℝ) + 1) *
              (B₀ * (4 / 3) ^ (h₁ + 1) * (3 / 4) ^ (l - v.length))) :=
            mul_le_mul_of_nonneg_left hX (by norm_num)
          _ ≤ _ := by
            have h3 : 0 ≤ ((d : ℝ) + 1) * (B₀ * (4 / 3) ^ (h₁ + 1) * (3 / 4) ^ (l - v.length)) :=
              mul_nonneg (by positivity) hB2
            linarith
    · have hk := key (l - v.length) hpos v hv hv0 (by omega)
      have hp1 := h4b_occ_le_one hlam v
      have hp0 := h4b_occ_nonneg hlam v
      have hB : 0 ≤ B₀ * (3 / 4 : ℝ) ^ (l - v.length - h₁) := mul_nonneg hB₀ (by positivity)
      calc h4b_V S lam l v ≤ occMsg S lam v * (B₀ * (3 / 4) ^ (l - v.length - h₁)) := hk
        _ ≤ B₀ * (3 / 4) ^ (l - v.length - h₁) := mul_le_of_le_one_left hB hp1
        _ ≤ _ := (hfin2 _).trans hfin1

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **(H4), second bound**, the name requested by the proving workflow: the same statement as
`N.h4b` (the implication from the frozen `h3`, `h4a`, `c5_msg`, `cfg_split` to the frozen `h4b`). -/
theorem h4b_proof
    (H_h3 : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ (l : ℕ) (β : Finset (List α)),
      β ⊆ level S l → ∀ (v : List α), v ∈ S → v.length < l →
      Hrat S lam l β v =
        1 / (1 - occMsg S lam v + occMsg S lam v * ∏ i, Hrat S lam l β (v ++ [i])))
    (H_h4a : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
        (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (β : Finset (List α)),
          β ⊆ level S l → ∀ v ∈ S, v.length ≤ l →
            |Hrat S lam l β v - 1| ≤ C / Real.sqrt (1 + ((l - v.length : ℕ) : ℝ)))
    (H_c5_msg : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 0 < b → b ≤ ρ →
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam →
            (∀ v : List α, v ≠ [] → (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam v i) ^ b ≤ 1) ∧
            ((d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b ≤
              ((d : ℝ) + 1) * (d : ℝ) ^ b))
    (H_cfg_split : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ), ∀ v ∈ S, v.length ≤ l →
        hcE (subtree S v) lam (fun J => (Hrat S lam l (lev l J) v - 1) ^ 2) ≤
          C * Real.exp (-(c * ((l - v.length : ℕ) : ℝ))) :=
  N.h4b H_h3 H_h4a H_c5_msg H_cfg_split hd hlo

end CritFPTAS.SCHeat

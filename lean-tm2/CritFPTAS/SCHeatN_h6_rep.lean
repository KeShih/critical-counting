import CritFPTAS.SCHeatDefs
import CritFPTAS.SCClockHC

/-!
# SC-HEAT node `h6_rep` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§11 plan, §12 log).
This file proves the frozen statement `CritFPTAS.SCHeat.h6_rep` of `SCHeatNodes.lean` (restated
verbatim as the conclusion of `CritFPTAS.SCHeat.h6_rep_proof`; alias `CritFPTAS.SCHeat.N.h6_rep`)
from three of its `may_assume` entries, taken as explicit hypotheses, verbatim the frozen
statements at `α : Type` (universe `0`, the universe of `h6_rep`):
* `H_cfg_split` = frozen `cfg_split` (Gibbs factorization at a vertex),
* `H_h3` = frozen `h3` (`H_v = 1/(q_v + p_v ∏ H_{vi})`),
* `H_h5_ident` = frozen `h5_ident` (the (H5) transfer identity).
`tree_rec` and `reroot` (also in `may_assume`) are not used. The file does **not** import
`SCHeatNodes` (it imports only the sorry-free definitions module `SCHeatDefs` and the root module
`SCClockHC`). Sorry-free; no new axioms.

## Proof (heat.md §1; C-3 (*), Lemma A(b)): joint induction on `h = l − |v|`

Natural constants `C₀ = 1 + λ_c`, `K = d + 2(1+λ_c)(d+4)`; form (i) is proved with `d^{−(h−1)}`
and the exported constant is `C = d·C₀` (heat.md: "the constant absorbs one `d`").
* **Gibbs layer** (`H6R.fubE`, `H6R.condLev_prod`, `H6R.nf_vsplit`, `H6R.tower`,
  `H6R.eq_of_tests`): Fubini across the edge `(c.dropLast, c)` from `cfg_split`, factorization of
  the level conditional expectations, the vertex split `Z = Z₀ + λ_u Z₁`, the tower property
  `E[φ(B)E[Y|B]] = E[φ(B)Y]`, and pointwise identification from all tests of the level data.
* **Density** (`H6R.density`, by induction on `h` with `h3` and the product over the children,
  `H6R.density_children`): `E_⊗[φ(B)] = E_v[φ(B) H_v(B)]` ("the density of the data under the
  parent law is `H_v^{-1}`"); hence `E_v[φ] = E_⊗[φ/H_v]` strictly above the level.
* **(i) from (ii) at the children** (`H6R.repQ`, Doob splitting over the children by
  `Finset.induction`, `H6R.rep_combine`): the average over the data under the new child is a
  centred product-law test of the other children with the same partial Lipschitz constants;
  each Doob difference is a centred test of the data under the child, `Λ`-Lipschitz in `H_c`
  (form (ii) is stated internally for tests `f` of the level data with
  `|f β − f β'| ≤ Λ|H_v β − H_v β'|`, which is the clamp/extension-free version of "`F` Lipschitz");
  its coefficients may depend on the data of the other children.
* **(ii) from (i)** (`H6R.repII_of_repI`): `G = F(H_v)/H_v` is centred under the product law;
  its partial Lipschitz constant is `p_v ∏_{k≠c} H_k (H_v + Λ⁻¹|F|) Λ ≤ (δ+θ)(1+c₁θ)^{|α|}
  (1+2c₁θ) Λ` (`H6R.G_lip`, `H6R.lip_alg`, with `|F| ≤ Λ·diam H_v ≤ Λc₁θ` by centring and
  `|H_u − 1|, diam H_u ≤ c₁θ^∞(v)`, `c₁ = 2(1+λ_c)`, `H6R.Hrat_theta`); the (H5) transfer under both
  laws multiplies the coefficient at `s` by `H_v^{(s)} = H_v(insert s ·) ≤ 1 + c₁θ`
  (`H6R.transfer`). **Factor bound** (C-3 Lemma A(b), `H6R.factor_le`):
  `(δ+θ)(1+c₁θ)^{d+1}(1+2c₁θ)(1+c₁θ) ≤ δ e^{(d + c₁(d+4))θ}` (from `1 + x ≤ eˣ`).
* **Leaf `h = 0`** (`H6R.repII_base`): `F(H_v) = (F(0) − F(1/q_v))·E[Y_v|B]`, `|a| ≤ Λ/q_v ≤
  (1+λ_c)Λ`. **Deleted vertex** (`H6R.repII_notMem`): `H_v ≡ 1`, so a centred test vanishes.

Reused: `CritFPTAS.SCAn.Poisson.mem_indepSets_iff`, `hcWt_pos`; `CritFPTAS.SCClock.
empty_mem_indepSets`, `SCClock.sum_filter_mem_eq` (the vertex split); `CritFPTAS.delN`,
`CritFPTAS.lamc_pos`; `SCHeat.thetaInf_nonneg`; Mathlib `Finset.sum_coe_sort`,
`Finset.sum_fiberwise_of_maps_to`, `Finset.sdiff_union_inter`, `Finset.mul_prod_erase`,
`Finset.prod_le_prod₀`, `Finset.Ico_add_one_left_eq_Ioo`, `Finset.Ioo_insert_left`,
`List.prefix_of_prefix_length_le`, `List.prefix_concat_iff`, `List.prefix_iff_eq_take`,
`List.dropLast_prefix`, `Real.add_one_le_exp`, `Real.exp_nat_mul`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

universe u

namespace CritFPTAS.SCHeat.H6R

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- The frozen statement of `cfg_split`, at a fixed alphabet. -/
def CfgSplitAt (α : Type u) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Finset (List α)) (lam : List α → ℝ) (v : List α)
    (F : Finset (List α) → Finset (List α) → ℝ),
    ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
      ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
        (if v ≠ [] ∧ v.dropLast ∈ I.1 then
          ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
        else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1)

variable {α : Type u} [Fintype α] [DecidableEq α]

/-! ### Generic Gibbs layer -/

section Gibbs

variable {X : Finset (List α)} {lam : List α → ℝ}

lemma cfg_sub (I : Cfg X) : I.1 ⊆ X := ((mem_indepSets_iff (treeG α)).1 I.2).1

lemma wt_pos (hX : ∀ x ∈ X, 0 < lam x) (I : Cfg X) : 0 < wt X lam I :=
  hcWt_pos (treeG α) hX I

lemma hcZ_pos (hX : ∀ x ∈ X, 0 < lam x) : 0 < hcZ X lam := by
  have : Nonempty (Cfg X) := ⟨⟨∅, SCClock.empty_mem_indepSets (G := treeG α) X⟩⟩
  exact sum_pos (fun I _ => wt_pos hX I) univ_nonempty

lemma hcE_congr' {φ ψ : Finset (List α) → ℝ} (h : ∀ I : Cfg X, φ I.1 = ψ I.1) :
    hcE X lam φ = hcE X lam ψ := by
  unfold hcE; congr 1; exact sum_congr rfl fun I _ => by rw [h I]

lemma hcE_const' (hX : ∀ x ∈ X, 0 < lam x) {φ : Finset (List α) → ℝ} (c : ℝ)
    (h : ∀ I : Cfg X, φ I.1 = c) : hcE X lam φ = c := by
  unfold hcE
  rw [sum_congr rfl fun I _ => by rw [h I], ← sum_mul]
  unfold hcZ
  exact mul_div_cancel_left₀ c (hcZ_pos hX).ne'

lemma hcE_add (φ ψ : Finset (List α) → ℝ) :
    hcE X lam (fun J => φ J + ψ J) = hcE X lam φ + hcE X lam ψ := by
  unfold hcE; rw [← add_div]; congr 1; rw [← sum_add_distrib]
  exact sum_congr rfl fun I _ => by ring

lemma hcE_sub (φ ψ : Finset (List α) → ℝ) :
    hcE X lam (fun J => φ J - ψ J) = hcE X lam φ - hcE X lam ψ := by
  unfold hcE; rw [← sub_div]; congr 1; rw [← sum_sub_distrib]
  exact sum_congr rfl fun I _ => by ring

lemma hcE_mul_left (c : ℝ) (φ : Finset (List α) → ℝ) :
    hcE X lam (fun J => c * φ J) = c * hcE X lam φ := by
  unfold hcE; rw [← mul_div_assoc, mul_sum]; congr 1
  exact sum_congr rfl fun I _ => by ring

lemma hcE_sum {ι : Type*} (T : Finset ι) (φ : ι → Finset (List α) → ℝ) :
    hcE X lam (fun J => ∑ s ∈ T, φ s J) = ∑ s ∈ T, hcE X lam (φ s) := by
  unfold hcE; rw [← sum_div]; congr 1
  rw [sum_comm]; exact sum_congr rfl fun I _ => by rw [mul_sum]

lemma hcE_le (hX : ∀ x ∈ X, 0 < lam x) {φ : Finset (List α) → ℝ} {M : ℝ}
    (h : ∀ I : Cfg X, φ I.1 ≤ M) : hcE X lam φ ≤ M := by
  unfold hcE
  rw [div_le_iff₀ (hcZ_pos hX)]
  unfold hcZ; rw [mul_sum]
  exact sum_le_sum fun I _ => by
    rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (h I) (wt_pos hX I).le

lemma le_hcE (hX : ∀ x ∈ X, 0 < lam x) {φ : Finset (List α) → ℝ} {m : ℝ}
    (h : ∀ I : Cfg X, m ≤ φ I.1) : m ≤ hcE X lam φ := by
  unfold hcE
  rw [le_div_iff₀ (hcZ_pos hX)]
  unfold hcZ; rw [mul_sum]
  exact sum_le_sum fun I _ => by
    rw [mul_comm m]; exact mul_le_mul_of_nonneg_left (h I) (wt_pos hX I).le

lemma abs_hcE_le (hX : ∀ x ∈ X, 0 < lam x) {φ : Finset (List α) → ℝ} {M : ℝ}
    (h : ∀ I : Cfg X, |φ I.1| ≤ M) : |hcE X lam φ| ≤ M := by
  rw [abs_le]
  constructor
  · exact le_hcE hX fun I => (abs_le.1 (h I)).1
  · exact hcE_le hX fun I => (abs_le.1 (h I)).2

lemma marg_nonneg (hX : ∀ x ∈ X, 0 < lam x) (x : List α) : 0 ≤ marg X lam x :=
  le_hcE hX fun I => by unfold ind; split_ifs <;> norm_num

lemma marg_le_one (hX : ∀ x ∈ X, 0 < lam x) (x : List α) : marg X lam x ≤ 1 :=
  hcE_le hX fun I => by unfold ind; split_ifs <;> norm_num

lemma marg_of_notMem {x : List α} (hx : x ∉ X) : marg X lam x = 0 := by
  unfold marg hcE
  rw [sum_eq_zero fun I _ => by
    rw [show ind x I.1 = 0 by unfold ind; rw [if_neg fun h => hx (cfg_sub I h)], mul_zero]]
  simp

/-! #### Levels -/

lemma lev_sub (l : ℕ) (J : Finset (List α)) : lev l J ⊆ J := filter_subset _ _

lemma lev_union (l : ℕ) (I J : Finset (List α)) : lev l (I ∪ J) = lev l I ∪ lev l J :=
  filter_union _ _ _

lemma lev_le_level {l : ℕ} {J : Finset (List α)} (hJ : J ⊆ X) : lev l J ⊆ level X l :=
  fun _ hγ => mem_filter.2 ⟨hJ (mem_filter.1 hγ).1, (mem_filter.1 hγ).2⟩

lemma lev_cfg_le (l : ℕ) (I : Cfg X) : lev l I.1 ⊆ level X l := lev_le_level (cfg_sub I)

lemma lev_of_level {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level X l) : lev l β = β :=
  filter_true_of_mem fun _ hγ => (mem_filter.1 (hβ hγ)).2

lemma level_sub (l : ℕ) : level X l ⊆ X := filter_subset _ _

lemma mem_level {l : ℕ} {γ : List α} : γ ∈ level X l ↔ γ ∈ X ∧ γ.length = l := mem_filter

lemma treeAdj_len {x y : List α} (h : (treeG α).Adj x y) :
    y.length = x.length + 1 ∨ x.length = y.length + 1 := by
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp

/-- A set of sites of a common depth is independent. -/
lemma level_mem_indep {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level X l) :
    β ∈ indepSets (treeG α) X := by
  rw [mem_indepSets_iff]
  refine ⟨hβ.trans (level_sub l), fun x hx y hy hxy => ?_⟩
  have h1 := (mem_filter.1 (hβ hx)).2
  have h2 := (mem_filter.1 (hβ hy)).2
  rcases treeAdj_len hxy with h | h <;> omega

/-- The level fibre weight `P(B_l = β)·Z`. -/
def fib (X : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α)) : ℝ :=
  ∑ I : Cfg X, if lev l I.1 = β then wt X lam I else 0

lemma fib_pos_of (hX : ∀ x ∈ X, 0 < lam x) {l : ℕ} (I₀ : Cfg X) :
    0 < fib X lam l (lev l I₀.1) := by
  unfold fib
  have hnn : ∀ I ∈ (univ : Finset (Cfg X)), 0 ≤ (if lev l I.1 = lev l I₀.1 then wt X lam I else 0) :=
    fun I _ => by split_ifs; exacts [(wt_pos hX I).le, le_rfl]
  refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ I₀))
  rw [if_pos rfl]; exact wt_pos hX I₀

lemma fib_pos (hX : ∀ x ∈ X, 0 < lam x) {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level X l) :
    0 < fib X lam l β := by
  have := fib_pos_of hX (l := l) ⟨β, level_mem_indep hβ⟩
  rwa [lev_of_level hβ] at this

/-- `condLev` of a function of the level data is that function. -/
lemma condLev_lev (hX : ∀ x ∈ X, 0 < lam x) {l : ℕ} (φ : Finset (List α) → ℝ)
    {β : Finset (List α)} (hβ : β ⊆ level X l) :
    condLev X lam l (fun J => φ (lev l J)) β = φ β := by
  unfold condLev
  have : (∑ I : Cfg X, if lev l I.1 = β then wt X lam I * φ (lev l I.1) else 0) =
      φ β * fib X lam l β := by
    unfold fib; rw [mul_sum]
    exact sum_congr rfl fun I _ => by by_cases h : lev l I.1 = β <;> simp [h, mul_comm]
  rw [this]
  exact mul_div_cancel_right₀ _ (fib_pos hX hβ).ne'

lemma condLev_congr {l : ℕ} {Y Y' : Finset (List α) → ℝ} (h : ∀ I : Cfg X, Y I.1 = Y' I.1)
    (β : Finset (List α)) : condLev X lam l Y β = condLev X lam l Y' β := by
  unfold condLev; congr 1; exact sum_congr rfl fun I _ => by rw [h I]

/-- **Tower property**: `E[φ(B) E[Y|B]] = E[φ(B) Y]`. -/
lemma tower (hX : ∀ x ∈ X, 0 < lam x) (l : ℕ) (φ Y : Finset (List α) → ℝ) :
    hcE X lam (fun J => φ (lev l J) * condLev X lam l Y (lev l J)) =
      hcE X lam (fun J => φ (lev l J) * Y J) := by
  unfold hcE; congr 1
  set g : Cfg X → Finset (List α) := fun I => lev l I.1 with hg
  have hmaps : ∀ I ∈ (univ : Finset (Cfg X)), g I ∈ univ.image g :=
    fun I _ => mem_image_of_mem g (mem_univ I)
  rw [← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun β hβ => ?_
  obtain ⟨I₀, -, hI₀⟩ := mem_image.1 hβ
  have hD : 0 < fib X lam l β := by rw [← hI₀]; exact fib_pos_of hX I₀
  have hfib : fib X lam l β = ∑ I ∈ univ.filter (fun I => g I = β), wt X lam I := by
    unfold fib; rw [sum_filter]
  have hNm : (∑ I : Cfg X, if lev l I.1 = β then wt X lam I * Y I.1 else 0) =
      ∑ I ∈ univ.filter (fun I => g I = β), wt X lam I * Y I.1 := by rw [sum_filter]
  have hcl : condLev X lam l Y β = (∑ I ∈ univ.filter (fun I => g I = β), wt X lam I * Y I.1) /
      fib X lam l β := by unfold condLev; rw [hNm]; rfl
  calc ∑ I ∈ univ.filter (fun I => g I = β),
        wt X lam I * (φ (lev l I.1) * condLev X lam l Y (lev l I.1))
      = ∑ I ∈ univ.filter (fun I => g I = β), wt X lam I * (φ β * condLev X lam l Y β) :=
        sum_congr rfl fun I hI => by rw [show lev l I.1 = β from (mem_filter.1 hI).2]
    _ = fib X lam l β * (φ β * condLev X lam l Y β) := by rw [← sum_mul, hfib]
    _ = φ β * ∑ I ∈ univ.filter (fun I => g I = β), wt X lam I * Y I.1 := by
        rw [hcl]; field_simp
    _ = ∑ I ∈ univ.filter (fun I => g I = β), wt X lam I * (φ (lev l I.1) * Y I.1) := by
        rw [mul_sum]
        exact sum_congr rfl fun I hI => by
          rw [show lev l I.1 = β from (mem_filter.1 hI).2]; ring

/-- **Pointwise identification** from all tests of the level data. -/
lemma eq_of_tests (hX : ∀ x ∈ X, 0 < lam x) (l : ℕ) (u₁ u₂ : Finset (List α) → ℝ)
    (h : ∀ g : Finset (List α) → ℝ, hcE X lam (fun J => u₁ (lev l J) * g (lev l J)) =
      hcE X lam (fun J => u₂ (lev l J) * g (lev l J))) :
    ∀ β ⊆ level X l, u₁ β = u₂ β := by
  intro β hβ
  have key : ∀ w : Finset (List α) → ℝ,
      hcE X lam (fun J => w (lev l J) * (if lev l J = β then 1 else 0)) =
        w β * (fib X lam l β / hcZ X lam) := by
    intro w
    unfold hcE fib; rw [← mul_div_assoc, mul_sum]; congr 1
    exact sum_congr rfl fun I _ => by by_cases h : lev l I.1 = β <;> simp [h, mul_comm]
  have h1 : hcE X lam (fun J => u₁ (lev l J) * (if lev l J = β then 1 else 0)) =
      hcE X lam (fun J => u₂ (lev l J) * (if lev l J = β then 1 else 0)) :=
    h (fun β' => if β' = β then 1 else 0)
  rw [key u₁, key u₂] at h1
  have hne : fib X lam l β / hcZ X lam ≠ 0 := (div_pos (fib_pos hX hβ) (hcZ_pos hX)).ne'
  exact mul_right_cancel₀ hne h1

end Gibbs

/-! ### Factorization (from `cfg_split`) -/

section Fub

variable {lam : List α → ℝ}

/-- `cfg_split` when the predecessor of `c` is outside `X` (or `c` is the root). -/
lemma nf_split (Hc : CfgSplitAt α) (X : Finset (List α)) (c : List α)
    (hc : c = [] ∨ c.dropLast ∉ X) (F : Finset (List α) → Finset (List α) → ℝ) :
    ∑ I : Cfg X, wt X lam I * F (I.1 \ subtree X c) (I.1 ∩ subtree X c) =
      ∑ I : Cfg (X \ subtree X c), wt (X \ subtree X c) lam I *
        ∑ J : Cfg (subtree X c), wt (subtree X c) lam J * F I.1 J.1 := by
  rw [Hc X lam c F]
  refine sum_congr rfl fun I _ => ?_
  rw [if_neg]
  rintro ⟨hne, hmem⟩
  rcases hc with h | h
  · exact hne h
  · exact h (mem_sdiff.1 (cfg_sub I hmem)).1

/-- **Fubini** for the Gibbs expectation across the edge `(c.dropLast, c)` when the predecessor
is outside `X`. -/
lemma fubE (Hc : CfgSplitAt α) (X : Finset (List α)) (c : List α)
    (hc : c = [] ∨ c.dropLast ∉ X) (F : Finset (List α) → Finset (List α) → ℝ) :
    hcE X lam (fun J => F (J \ subtree X c) (J ∩ subtree X c)) =
      hcE (X \ subtree X c) lam (fun I => hcE (subtree X c) lam (fun J => F I J)) := by
  have h1 := nf_split (lam := lam) Hc X c hc F
  have h2 := nf_split (lam := lam) Hc X c hc (fun _ _ => 1)
  simp only [mul_one] at h2
  have e : ∑ I : Cfg (X \ subtree X c), wt (X \ subtree X c) lam I *
      hcE (subtree X c) lam (fun J => F I.1 J) =
      (∑ I : Cfg (X \ subtree X c), wt (X \ subtree X c) lam I *
        ∑ J : Cfg (subtree X c), wt (subtree X c) lam J * F I.1 J.1) / hcZ (subtree X c) lam := by
    rw [sum_div]; exact sum_congr rfl fun I _ => by unfold hcE; rw [mul_div_assoc]
  show (∑ I : Cfg X, wt X lam I * F (I.1 \ subtree X c) (I.1 ∩ subtree X c)) / hcZ X lam =
    (∑ I : Cfg (X \ subtree X c), wt (X \ subtree X c) lam I *
      hcE (subtree X c) lam (fun J => F I.1 J)) / hcZ (X \ subtree X c) lam
  rw [e, h1, div_div]
  unfold hcZ
  rw [h2, ← sum_mul, mul_comm]

/-- Fubini in the union form. -/
lemma fubE' (Hc : CfgSplitAt α) (X : Finset (List α)) (c : List α)
    (hc : c = [] ∨ c.dropLast ∉ X) (φ : Finset (List α) → ℝ) :
    hcE X lam φ =
      hcE (X \ subtree X c) lam (fun I => hcE (subtree X c) lam (fun J => φ (I ∪ J))) := by
  have := fubE (lam := lam) Hc X c hc (fun I J => φ (I ∪ J))
  simp only [sdiff_union_inter] at this
  exact this

/-- The level data of a union over the two sides of the edge. -/
lemma lev_union_eq_iff (l : ℕ) {T O J : Finset (List α)} (hO : Disjoint O T) (hJ : J ⊆ T)
    (β : Finset (List α)) :
    lev l (O ∪ J) = β ↔ lev l O = β \ T ∧ lev l J = β ∩ T := by
  rw [lev_union]
  have hOT : Disjoint (lev l O) T := disjoint_of_subset_left (lev_sub l O) hO
  have hJT : lev l J ⊆ T := (lev_sub l J).trans hJ
  constructor
  · rintro rfl
    constructor
    · rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hOT, sdiff_eq_empty_iff_subset.2 hJT,
        union_empty]
    · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hOT, empty_union,
        inter_eq_left.2 hJT]
  · rintro ⟨h1, h2⟩
    rw [h1, h2, sdiff_union_inter]

/-- **Conditional expectations factorize** across the edge `(c.dropLast, c)`. -/
lemma condLev_prod (Hc : CfgSplitAt α) (X : Finset (List α)) (c : List α)
    (hc : c = [] ∨ c.dropLast ∉ X) (l : ℕ) (Y₁ Y₂ : Finset (List α) → ℝ)
    (β : Finset (List α)) :
    condLev X lam l (fun J => Y₁ (J \ subtree X c) * Y₂ (J ∩ subtree X c)) β =
      condLev (X \ subtree X c) lam l Y₁ (β \ subtree X c) *
        condLev (subtree X c) lam l Y₂ (β ∩ subtree X c) := by
  have hdisj : ∀ I : Cfg (X \ subtree X c), Disjoint I.1 (subtree X c) :=
    fun I => disjoint_of_subset_left (cfg_sub I) sdiff_disjoint
  have hsplit : ∀ W₁ W₂ : Finset (List α) → ℝ,
      (∑ I : Cfg X, if lev l I.1 = β then
          wt X lam I * (W₁ (I.1 \ subtree X c) * W₂ (I.1 ∩ subtree X c)) else 0) =
        (∑ I : Cfg (X \ subtree X c), if lev l I.1 = β \ subtree X c then
            wt (X \ subtree X c) lam I * W₁ I.1 else 0) *
          (∑ J : Cfg (subtree X c), if lev l J.1 = β ∩ subtree X c then
            wt (subtree X c) lam J * W₂ J.1 else 0) := by
    intro W₁ W₂
    have := nf_split (lam := lam) Hc X c hc
      (fun O J => if lev l (O ∪ J) = β then W₁ O * W₂ J else 0)
    simp only [sdiff_union_inter] at this
    rw [show (∑ I : Cfg X, if lev l I.1 = β then
          wt X lam I * (W₁ (I.1 \ subtree X c) * W₂ (I.1 ∩ subtree X c)) else 0) =
        ∑ I : Cfg X, wt X lam I *
          (if lev l I.1 = β then W₁ (I.1 \ subtree X c) * W₂ (I.1 ∩ subtree X c) else 0) from
        sum_congr rfl fun I _ => by split_ifs <;> ring, this, sum_mul]
    refine sum_congr rfl fun I _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun J _ => ?_
    have hiff := lev_union_eq_iff l (hdisj I) (cfg_sub J) β
    by_cases h1 : lev l I.1 = β \ subtree X c <;> by_cases h2 : lev l J.1 = β ∩ subtree X c <;>
      simp only [hiff, h1, h2, and_self, and_true, and_false, if_true, if_false] <;> ring
  unfold condLev
  rw [hsplit Y₁ Y₂, show (∑ I : Cfg X, if lev l I.1 = β then wt X lam I else 0) =
      ∑ I : Cfg X, if lev l I.1 = β then wt X lam I * ((fun _ => (1 : ℝ)) (I.1 \ subtree X c) *
        (fun _ => (1 : ℝ)) (I.1 ∩ subtree X c)) else 0 from sum_congr rfl fun I _ => by simp,
    hsplit (fun _ => 1) (fun _ => 1)]
  simp only [mul_one]
  exact mul_div_mul_comm _ _ _ _

/-- Vertex split: `Σ_X = Σ_{X−u} + λ_u Σ_{X−N[u]} ∘ insert u`. -/
lemma nf_vsplit (X : Finset (List α)) {u : List α} (hu : u ∈ X)
    (φ : Finset (List α) → ℝ) :
    ∑ I : Cfg X, wt X lam I * φ I.1 =
      ∑ I : Cfg (X.erase u), wt (X.erase u) lam I * φ I.1 +
        lam u * ∑ I : Cfg (delN (treeG α) X u), wt (delN (treeG α) X u) lam I *
          φ (insert u I.1) := by
  have e1 : ∑ I : Cfg X, wt X lam I * φ I.1 =
      ∑ I ∈ indepSets (treeG α) X, (∏ x ∈ I, lam x) * φ I :=
    Finset.sum_coe_sort (indepSets (treeG α) X) (fun I => (∏ x ∈ I, lam x) * φ I)
  have e2 : ∑ I : Cfg (X.erase u), wt (X.erase u) lam I * φ I.1 =
      ∑ I ∈ indepSets (treeG α) (X.erase u), (∏ x ∈ I, lam x) * φ I :=
    Finset.sum_coe_sort (indepSets (treeG α) (X.erase u)) (fun I => (∏ x ∈ I, lam x) * φ I)
  have e3 : ∑ I : Cfg (delN (treeG α) X u), wt (delN (treeG α) X u) lam I * φ (insert u I.1) =
      ∑ I ∈ indepSets (treeG α) (delN (treeG α) X u), (∏ x ∈ I, lam x) * φ (insert u I) :=
    Finset.sum_coe_sort (indepSets (treeG α) (delN (treeG α) X u))
      (fun I => (∏ x ∈ I, lam x) * φ (insert u I))
  rw [e1, e2, e3]
  rw [← sum_filter_add_sum_filter_not (indepSets (treeG α) X) (fun I => u ∈ I), add_comm]
  congr 1
  · congr 1
    ext I
    rw [mem_filter, mem_indepSets_iff, mem_indepSets_iff, subset_erase]
    tauto
  · rw [SCClock.sum_filter_mem_eq hu, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    have huJ : u ∉ J := by
      intro h
      have := ((mem_indepSets_iff (treeG α)).1 hJ).1 h
      unfold delN at this
      rw [mem_filter, mem_erase] at this
      exact this.1.1 rfl
    rw [prod_insert huJ]; ring

lemma delN_sub_erase (X : Finset (List α)) (u : List α) : delN (treeG α) X u ⊆ X.erase u :=
  filter_subset _ _

lemma sum_wt_mono {X Y : Finset (List α)} (hXY : X ⊆ Y) (hY : ∀ x ∈ Y, 0 < lam x) :
    hcZ X lam ≤ hcZ Y lam := by
  have e1 : hcZ X lam = ∑ I ∈ indepSets (treeG α) X, ∏ x ∈ I, lam x :=
    Finset.sum_coe_sort (indepSets (treeG α) X) (fun I => ∏ x ∈ I, lam x)
  have e2 : hcZ Y lam = ∑ I ∈ indepSets (treeG α) Y, ∏ x ∈ I, lam x :=
    Finset.sum_coe_sort (indepSets (treeG α) Y) (fun I => ∏ x ∈ I, lam x)
  rw [e1, e2]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun I hI _ => ?_
  · intro I hI
    rw [mem_indepSets_iff] at hI ⊢
    exact ⟨hI.1.trans hXY, hI.2⟩
  · exact prod_nonneg fun x hx =>
      (hY x (((mem_indepSets_iff (treeG α)).1 hI).1 hx)).le

end Fub

end CritFPTAS.SCHeat.H6R

namespace CritFPTAS.SCHeat.H6R

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

variable {α : Type u} [Fintype α] [DecidableEq α]

/-! ### Words and prefixes -/

section Words

lemma pre_child_eq {v s : List α} {i j : α} (hi : v ++ [i] <+: s) (hj : v ++ [j] <+: s) :
    i = j := by
  have h := List.prefix_of_prefix_length_le hi hj (by simp)
  have h2 := h.eq_of_length (by simp)
  simpa using h2

lemma pre_dropLast {c s : List α} (h : c <+: s) (hne : c ≠ s) : c <+: s.dropLast := by
  have hs : s ≠ [] := by
    rintro rfl
    exact hne (List.prefix_nil.1 h)
  rw [← List.dropLast_append_getLast hs] at h
  rcases List.prefix_concat_iff.1 h with h | h
  · exact absurd (h.trans (List.dropLast_append_getLast hs)) hne
  · exact h

lemma pre_lt_of_ne {v γ : List α} (h : v <+: γ) (hne : γ ≠ v) : v.length < γ.length := by
  rcases lt_or_eq_of_le h.length_le with h' | h'
  · exact h'
  · exact absurd (h.eq_of_length h').symm hne

lemma child_pre_of {v γ : List α} (h : v <+: γ) (hl : v.length < γ.length) :
    ∃ i, v ++ [i] <+: γ := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp at hl
  | cons i t => exact ⟨i, ⟨t, by simp⟩⟩

lemma dropLast_child (v : List α) (i : α) : (v ++ [i]).dropLast = v := by simp

end Words

/-! ### Subtrees, the strict descendant sets and the sets `RA` -/

section Sets

/-- The strict descendants of `v` (the product law of the children). -/
abbrev sub0 (S : Finset (List α)) (v : List α) : Finset (List α) := (subtree S v).erase v

/-- The strict descendants of `v` with the children of `v` deleted (`σ_v = 1`). -/
abbrev sub1 (S : Finset (List α)) (v : List α) : Finset (List α) :=
  delN (treeG α) (subtree S v) v

/-- The strict descendants of `v` (inside `Y`) under the children in `A`. -/
def RA (Y : Finset (List α)) (v : List α) (A : Finset α) : Finset (List α) :=
  Y.filter (fun γ => ∃ i ∈ A, v ++ [i] <+: γ)

lemma mem_subtree {S : Finset (List α)} {v γ : List α} :
    γ ∈ subtree S v ↔ γ ∈ S ∧ v <+: γ := mem_filter

lemma subtree_sub (S : Finset (List α)) (v : List α) : subtree S v ⊆ S := filter_subset _ _

lemma subtree_subtree (S : Finset (List α)) {v c : List α} (h : v <+: c) :
    subtree (subtree S v) c = subtree S c := by
  ext γ; simp only [mem_subtree]
  exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, h.trans h'.2⟩, h'.2⟩⟩

lemma mem_sub0 {S : Finset (List α)} {v γ : List α} :
    γ ∈ sub0 S v ↔ γ ∈ S ∧ v <+: γ ∧ γ ≠ v := by
  simp only [sub0, mem_erase, mem_subtree]; tauto

lemma sub0_strict (S : Finset (List α)) (v : List α) :
    ∀ γ ∈ sub0 S v, v <+: γ ∧ v.length < γ.length := fun γ hγ => by
  obtain ⟨-, h1, h2⟩ := mem_sub0.1 hγ
  exact ⟨h1, pre_lt_of_ne h1 h2⟩

lemma subtree_sub0 (S : Finset (List α)) {v c : List α} (h : v <+: c)
    (hl : v.length < c.length) : subtree (sub0 S v) c = subtree S c := by
  ext γ; simp only [mem_subtree, mem_sub0]
  constructor
  · rintro ⟨⟨h1, -, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, h.trans h2, fun he => ?_⟩, h2⟩
    have := h2.length_le; rw [he] at this; omega

lemma mem_sub1 {S : Finset (List α)} {v γ : List α} :
    γ ∈ sub1 S v ↔ γ ∈ S ∧ v <+: γ ∧ γ ≠ v ∧ ¬ (treeG α).Adj v γ := by
  simp only [sub1, delN, mem_filter, mem_erase, mem_subtree]; tauto

lemma sub1_sub_sub0 (S : Finset (List α)) (v : List α) : sub1 S v ⊆ sub0 S v :=
  filter_subset _ _

lemma subtree_sub1 (S : Finset (List α)) (v : List α) (i : α) :
    subtree (sub1 S v) (v ++ [i]) = sub0 S (v ++ [i]) := by
  ext γ; simp only [mem_subtree, mem_sub1, mem_sub0]
  constructor
  · rintro ⟨⟨h1, -, -, h4⟩, h5⟩
    refine ⟨h1, h5, fun he => h4 ?_⟩
    rw [he]; exact Or.inl ⟨i, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    have hv : v <+: γ := (List.prefix_append v [i]).trans h2
    have hl : (v ++ [i]).length ≤ γ.length := h2.length_le
    refine ⟨⟨h1, hv, fun he => ?_, fun hadj => ?_⟩, h2⟩
    · rw [he] at hl; simp at hl
    · rcases hadj with ⟨j, rfl⟩ | ⟨j, hj⟩
      · have := pre_child_eq h2 (List.prefix_refl (v ++ [j]))
        subst this; exact h3 rfl
      · rw [hj] at hl; simp at hl

lemma mem_RA {Y : Finset (List α)} {v γ : List α} {A : Finset α} :
    γ ∈ RA Y v A ↔ γ ∈ Y ∧ ∃ i ∈ A, v ++ [i] <+: γ := mem_filter

lemma RA_sub (Y : Finset (List α)) (v : List α) (A : Finset α) : RA Y v A ⊆ Y :=
  filter_subset _ _

lemma RA_subtree (Y : Finset (List α)) (v : List α) {A : Finset α} {i : α} (hi : i ∈ A) :
    subtree (RA Y v A) (v ++ [i]) = subtree Y (v ++ [i]) := by
  ext γ; simp only [mem_subtree, mem_RA]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, i, hi, h.2⟩, h.2⟩⟩

lemma RA_sdiff (Y : Finset (List α)) (v : List α) {A : Finset α} {i : α} (hi : i ∉ A) :
    RA Y v (insert i A) \ subtree (RA Y v (insert i A)) (v ++ [i]) = RA Y v A := by
  rw [RA_subtree Y v (mem_insert_self i A)]
  ext γ; simp only [mem_sdiff, mem_RA, mem_subtree, mem_insert]
  constructor
  · rintro ⟨⟨h1, j, hj, h2⟩, h3⟩
    rcases hj with rfl | hj
    · exact absurd ⟨h1, h2⟩ h3
    · exact ⟨h1, j, hj, h2⟩
  · rintro ⟨h1, j, hj, h2⟩
    refine ⟨⟨h1, j, Or.inr hj, h2⟩, fun h3 => ?_⟩
    have := pre_child_eq h3.2 h2
    subst this; exact hi hj

lemma RA_empty (Y : Finset (List α)) (v : List α) : RA Y v ∅ = ∅ := by
  ext γ; simp [mem_RA]

lemma RA_univ {Y : Finset (List α)} {v : List α}
    (hY : ∀ γ ∈ Y, v <+: γ ∧ v.length < γ.length) : RA Y v univ = Y := by
  ext γ; simp only [mem_RA, mem_univ, true_and]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨i, hi⟩ := child_pre_of (hY γ h).1 (hY γ h).2
  exact ⟨i, hi⟩

lemma RA_strict {Y : Finset (List α)} {v : List α} (A : Finset α) :
    ∀ γ ∈ RA Y v A, v <+: γ ∧ v.length < γ.length := fun γ hγ => by
  obtain ⟨-, i, -, h⟩ := mem_RA.1 hγ
  refine ⟨(List.prefix_append v [i]).trans h, ?_⟩
  have := h.length_le; simp at this; omega

lemma notMem_of_strict {X : Finset (List α)} {v : List α}
    (hX : ∀ γ ∈ X, v <+: γ ∧ v.length < γ.length) : v ∉ X := fun h => by
  have := (hX v h).2; omega

/-- The two sides of the edge `(v, v ++ [i])` inside a set of strict descendants of `v`. -/
lemma level_split (X : Finset (List α)) (c : List α) (l : ℕ) :
    level X l = level (X \ subtree X c) l ∪ level (subtree X c) l := by
  unfold level
  rw [← filter_union, sdiff_union_of_subset (subtree_sub X c)]

lemma level_disj (X : Finset (List α)) (c : List α) (l : ℕ) :
    Disjoint (level (X \ subtree X c) l) (level (subtree X c) l) :=
  disjoint_filter_filter sdiff_disjoint

end Sets

/-! ### Locality of the messages -/

section Local

variable {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ}

lemma postMsg_local {β β' : Finset (List α)} {c : List α}
    (h : ∀ s, c <+: s → (s ∈ β ↔ s ∈ β')) : postMsg S lam l β c = postMsg S lam l β' c := by
  unfold postMsg
  split_ifs with hc
  · simp only [ind, h c (List.prefix_refl c)]
  · unfold occMsg
    congr 1
    ext γ
    simp only [subtree, truncPin, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, fun s hs he => ?_⟩, h3⟩
      have hcs : c <+: s := h3.trans (he ▸ List.dropLast_prefix s)
      exact h2 s ((h s hcs).2 hs) he
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, fun s hs he => ?_⟩, h3⟩
      have hcs : c <+: s := h3.trans (he ▸ List.dropLast_prefix s)
      exact h2 s ((h s hcs).1 hs) he

lemma Hrat_local {β β' : Finset (List α)} {c : List α}
    (h : ∀ s, c <+: s → (s ∈ β ↔ s ∈ β')) : Hrat S lam l β c = Hrat S lam l β' c := by
  unfold Hrat; rw [postMsg_local h]

lemma occMsg_notMem {c : List α} (hc : c ∉ S) : occMsg S lam c = 0 := by
  unfold occMsg
  exact marg_of_notMem fun h => hc (subtree_sub S c h)

lemma Hrat_notMem {β : Finset (List α)} (hβ : β ⊆ level S l) {c : List α} (hc : c ∉ S) :
    Hrat S lam l β c = 1 := by
  unfold Hrat postMsg
  rw [occMsg_notMem hc]
  split_ifs with h
  · unfold ind; rw [if_neg fun h' => hc (level_sub l (hβ h'))]; norm_num
  · rw [occMsg_notMem (S := truncPin S l β)
      (fun h' => hc ((filter_subset _ _ |>.trans (filter_subset _ _)) h'))]
    norm_num

lemma occMsg_eq_of_subtree {X X' : Finset (List α)} {s : List α}
    (h : subtree X s = subtree X' s) : occMsg X lam s = occMsg X' lam s := by
  unfold occMsg; rw [h]

end Local

/-! ### Bounds on the messages -/

section Bounds

variable {S : Finset (List α)} {lam : List α → ℝ}

lemma occMsg_nonneg (hlam : ∀ x ∈ S, 0 < lam x) (u : List α) : 0 ≤ occMsg S lam u :=
  marg_nonneg (fun x hx => hlam x (subtree_sub S u hx)) u

lemma occMsg_le_one (hlam : ∀ x ∈ S, 0 < lam x) (u : List α) : occMsg S lam u ≤ 1 :=
  marg_le_one (fun x hx => hlam x (subtree_sub S u hx)) u

lemma postMsg_nonneg (hlam : ∀ x ∈ S, 0 < lam x) (l : ℕ) (β : Finset (List α)) (u : List α) :
    0 ≤ postMsg S lam l β u := by
  unfold postMsg; split_ifs
  · unfold ind; split_ifs <;> norm_num
  · exact occMsg_nonneg (fun x hx => hlam x ((filter_subset _ _ |>.trans (filter_subset _ _)) hx)) u

lemma postMsg_le_one (hlam : ∀ x ∈ S, 0 < lam x) (l : ℕ) (β : Finset (List α)) (u : List α) :
    postMsg S lam l β u ≤ 1 := by
  unfold postMsg; split_ifs
  · unfold ind; split_ifs <;> norm_num
  · exact occMsg_le_one (fun x hx => hlam x ((filter_subset _ _ |>.trans (filter_subset _ _)) hx)) u

/-- The split of the subtree law at its root: `Z = Z₀ + λ_u Z₁`, `p_u = λ_u Z₁ / Z`. -/
lemma occ_split (hlam : ∀ x ∈ S, 0 < lam x) {u : List α} (hu : u ∈ S) :
    hcZ (subtree S u) lam = hcZ (sub0 S u) lam + lam u * hcZ (sub1 S u) lam ∧
      occMsg S lam u * hcZ (subtree S u) lam = lam u * hcZ (sub1 S u) lam := by
  have huT : u ∈ subtree S u := mem_subtree.2 ⟨hu, List.prefix_refl u⟩
  have h1 := nf_vsplit (lam := lam) (subtree S u) huT (fun _ => 1)
  have h2 := nf_vsplit (lam := lam) (subtree S u) huT (ind u)
  simp only [mul_one] at h1
  have hT : ∀ x ∈ subtree S u, 0 < lam x := fun x hx => hlam x (subtree_sub S u hx)
  refine ⟨h1, ?_⟩
  have hZ := (hcZ_pos hT).ne'
  have e0 : ∑ I : Cfg ((subtree S u).erase u), wt ((subtree S u).erase u) lam I * ind u I.1 = 0 :=
    sum_eq_zero fun I _ => by
      rw [show ind u I.1 = 0 by
        unfold ind; rw [if_neg fun h => (notMem_erase u _) (cfg_sub I h)], mul_zero]
  have e1 : ∑ I : Cfg (delN (treeG α) (subtree S u) u), wt (delN (treeG α) (subtree S u) u) lam I *
      ind u (insert u I.1) = hcZ (sub1 S u) lam := by
    unfold hcZ; exact sum_congr rfl fun I _ => by unfold ind; rw [if_pos (mem_insert_self _ _)]; ring
  unfold occMsg marg hcE
  rw [h2, e0, e1, zero_add, div_mul_cancel₀ _ hZ]

lemma one_sub_occ_ge (hlam : ∀ x ∈ S, 0 < lam x) {u : List α} (hu : u ∈ S) :
    1 / (1 + lam u) ≤ 1 - occMsg S lam u := by
  obtain ⟨h1, h2⟩ := occ_split hlam hu
  have hT : ∀ x ∈ subtree S u, 0 < lam x := fun x hx => hlam x (subtree_sub S u hx)
  have h0 : ∀ x ∈ sub0 S u, 0 < lam x := fun x hx => hT x (mem_of_mem_erase hx)
  have hZ := hcZ_pos hT
  have hZ0 := hcZ_pos h0
  have hle : hcZ (sub1 S u) lam ≤ hcZ (sub0 S u) lam := sum_wt_mono (sub1_sub_sub0 S u) h0
  have hlu := hlam u hu
  have hp : occMsg S lam u = lam u * hcZ (sub1 S u) lam / hcZ (subtree S u) lam := by
    rw [← h2, mul_div_cancel_right₀ _ hZ.ne']
  have hZ1 : 0 ≤ hcZ (sub1 S u) lam := le_trans (by norm_num) (le_of_lt (lt_of_lt_of_le
    (hcZ_pos (fun x hx => h0 x (sub1_sub_sub0 S u hx))) le_rfl))
  have hden : 0 < hcZ (sub0 S u) lam + lam u * hcZ (sub1 S u) lam := by positivity
  have key : 1 - lam u * hcZ (sub1 S u) lam / (hcZ (sub0 S u) lam + lam u * hcZ (sub1 S u) lam) =
      hcZ (sub0 S u) lam / (hcZ (sub0 S u) lam + lam u * hcZ (sub1 S u) lam) := by
    rw [eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']; ring
  rw [hp, h1, key, div_le_div_iff₀ (by positivity) hden]
  nlinarith [mul_le_mul_of_nonneg_left hle hlu.le]

lemma occMsg_lt_one (hlam : ∀ x ∈ S, 0 < lam x) {u : List α} (hu : u ∈ S) :
    occMsg S lam u < 1 := by
  have := one_sub_occ_ge hlam hu
  have : 0 < 1 / (1 + lam u) := by have := hlam u hu; positivity
  linarith

/-- The split of the subtree law at its root, for observables ignoring `σ_u`. -/
lemma hcE_root_split (hlam : ∀ x ∈ S, 0 < lam x) {u : List α} (hu : u ∈ S)
    (ψ : Finset (List α) → ℝ) (hψ : ∀ J, ψ (insert u J) = ψ J) :
    hcE (subtree S u) lam ψ = (1 - occMsg S lam u) * hcE (sub0 S u) lam ψ +
      occMsg S lam u * hcE (sub1 S u) lam ψ := by
  obtain ⟨h1, h2⟩ := occ_split hlam hu
  have hT : ∀ x ∈ subtree S u, 0 < lam x := fun x hx => hlam x (subtree_sub S u hx)
  have h0 : ∀ x ∈ sub0 S u, 0 < lam x := fun x hx => hT x (mem_of_mem_erase hx)
  have h1' : ∀ x ∈ sub1 S u, 0 < lam x := fun x hx => h0 x (sub1_sub_sub0 S u hx)
  have hZ := hcZ_pos hT
  have hZ0 := hcZ_pos h0
  have hZ1 := hcZ_pos h1'
  have huT : u ∈ subtree S u := mem_subtree.2 ⟨hu, List.prefix_refl u⟩
  have hN := nf_vsplit (lam := lam) (subtree S u) huT ψ
  simp only [hψ] at hN
  have hp : occMsg S lam u = lam u * hcZ (sub1 S u) lam / hcZ (subtree S u) lam := by
    rw [← h2, mul_div_cancel_right₀ _ hZ.ne']
  have hden : 0 < hcZ (sub0 S u) lam + lam u * hcZ (sub1 S u) lam := by rw [← h1]; exact hZ
  have hq : 1 - occMsg S lam u = hcZ (sub0 S u) lam / hcZ (subtree S u) lam := by
    rw [hp, h1, eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']; ring
  rw [hq, hp]
  unfold hcE
  rw [hN, h1]
  field_simp

end Bounds

/-! ### The innovations across an edge -/

section Ysh

variable {lam : List α → ℝ}

lemma ysh_T {X : Finset (List α)} {v : List α} (i : α)
    (hX : ∀ γ ∈ X, v <+: γ ∧ v.length < γ.length) {s : List α} (hs : s ∈ subtree X (v ++ [i]))
    {J : Finset (List α)} (hJ : J ⊆ X) :
    Ysh X lam s J = Ysh (subtree X (v ++ [i])) lam s (J ∩ subtree X (v ++ [i])) := by
  have hcs : v ++ [i] <+: s := (mem_subtree.1 hs).2
  have hind : ind s J = ind s (J ∩ subtree X (v ++ [i])) := by
    unfold ind; simp only [mem_inter, hs, and_true]
  have hiff : (s ≠ [] ∧ s.dropLast ∈ J) ↔ (s ≠ [] ∧ s.dropLast ∈ J ∩ subtree X (v ++ [i])) := by
    constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨hne, mem_inter.2 ⟨hmem, mem_subtree.2 ⟨hJ hmem, ?_⟩⟩⟩
      by_cases he : v ++ [i] = s
      · subst he
        rw [dropLast_child] at hmem
        exact absurd (hJ hmem) (notMem_of_strict hX)
      · exact pre_dropLast hcs he
    · rintro ⟨hne, hmem⟩
      exact ⟨hne, (mem_inter.1 hmem).1⟩
  have hpar : parInd s J = parInd s (J ∩ subtree X (v ++ [i])) := by
    unfold parInd; exact if_congr hiff rfl rfl
  unfold Ysh
  rw [occMsg_eq_of_subtree (subtree_subtree X hcs).symm, hind, hpar]

lemma ysh_O {X : Finset (List α)} {v : List α} (i : α)
    (hX : ∀ γ ∈ X, v <+: γ ∧ v.length < γ.length) {s : List α}
    (hs : s ∈ X \ subtree X (v ++ [i])) {J : Finset (List α)} (hJ : J ⊆ X) :
    Ysh X lam s J = Ysh (X \ subtree X (v ++ [i])) lam s (J \ subtree X (v ++ [i])) := by
  obtain ⟨hsX, hsT⟩ := mem_sdiff.1 hs
  have hncs : ¬ v ++ [i] <+: s := fun h => hsT (mem_subtree.2 ⟨hsX, h⟩)
  have hsub : subtree (X \ subtree X (v ++ [i])) s = subtree X s := by
    ext γ; simp only [mem_subtree, mem_sdiff]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun ⟨_, h3⟩ => ?_⟩, h2⟩
      rcases le_total s.length (v ++ [i]).length with hl | hl
      · have hsc := List.prefix_of_prefix_length_le h2 h3 hl
        rw [List.prefix_concat_iff] at hsc
        rcases hsc with he | hsv
        · exact hncs (he ▸ List.prefix_refl _)
        · have := hsv.length_le; have := (hX s hsX).2; omega
      · exact hncs (List.prefix_of_prefix_length_le h3 h2 hl)
  have hind : ind s J = ind s (J \ subtree X (v ++ [i])) := by
    unfold ind; simp only [mem_sdiff, hsT, not_false_eq_true, and_true]
  have hiff : (s ≠ [] ∧ s.dropLast ∈ J) ↔ (s ≠ [] ∧ s.dropLast ∈ J \ subtree X (v ++ [i])) := by
    constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨hne, mem_sdiff.2 ⟨hmem, fun h => hncs ?_⟩⟩
      exact (mem_subtree.1 h).2.trans (List.dropLast_prefix s)
    · rintro ⟨hne, hmem⟩
      exact ⟨hne, (mem_sdiff.1 hmem).1⟩
  have hpar : parInd s J = parInd s (J \ subtree X (v ++ [i])) := by
    unfold parInd; exact if_congr hiff rfl rfl
  unfold Ysh
  rw [occMsg_eq_of_subtree hsub.symm, hind, hpar]

variable (Hc : CfgSplitAt α)
include Hc

lemma condLev_T {X : Finset (List α)} {v : List α} (i : α)
    (hX : ∀ γ ∈ X, v <+: γ ∧ v.length < γ.length) (hlam : ∀ x ∈ X, 0 < lam x) (l : ℕ)
    {s : List α} (hs : s ∈ subtree X (v ++ [i])) {β : Finset (List α)} (hβ : β ⊆ level X l) :
    condLev X lam l (Ysh X lam s) β =
      condLev (subtree X (v ++ [i])) lam l (Ysh (subtree X (v ++ [i])) lam s)
        (β ∩ subtree X (v ++ [i])) := by
  have hc : v ++ [i] = [] ∨ (v ++ [i]).dropLast ∉ X := Or.inr (by
    rw [dropLast_child]; exact notMem_of_strict hX)
  have hp := condLev_prod (lam := lam) Hc X (v ++ [i]) hc l (fun _ => 1)
    (Ysh (subtree X (v ++ [i])) lam s) β
  simp only [one_mul] at hp
  rw [condLev_congr (Y' := fun J => Ysh (subtree X (v ++ [i])) lam s (J ∩ subtree X (v ++ [i])))
    (fun I => ysh_T i hX hs (cfg_sub I)), hp]
  have hO : ∀ x ∈ X \ subtree X (v ++ [i]), 0 < lam x := fun x hx => hlam x (mem_sdiff.1 hx).1
  have hβO : β \ subtree X (v ++ [i]) ⊆ level (X \ subtree X (v ++ [i])) l := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hγ
    exact mem_level.2 ⟨mem_sdiff.2 ⟨(mem_level.1 (hβ h1)).1, h2⟩, (mem_level.1 (hβ h1)).2⟩
  rw [show condLev (X \ subtree X (v ++ [i])) lam l (fun _ => (1 : ℝ))
      (β \ subtree X (v ++ [i])) = 1 from condLev_lev hO (fun _ => 1) hβO, one_mul]

lemma condLev_O {X : Finset (List α)} {v : List α} (i : α)
    (hX : ∀ γ ∈ X, v <+: γ ∧ v.length < γ.length) (hlam : ∀ x ∈ X, 0 < lam x) (l : ℕ)
    {s : List α} (hs : s ∈ X \ subtree X (v ++ [i])) {β : Finset (List α)}
    (hβ : β ⊆ level X l) :
    condLev X lam l (Ysh X lam s) β =
      condLev (X \ subtree X (v ++ [i])) lam l (Ysh (X \ subtree X (v ++ [i])) lam s)
        (β \ subtree X (v ++ [i])) := by
  have hc : v ++ [i] = [] ∨ (v ++ [i]).dropLast ∉ X := Or.inr (by
    rw [dropLast_child]; exact notMem_of_strict hX)
  have hp := condLev_prod (lam := lam) Hc X (v ++ [i]) hc l
    (Ysh (X \ subtree X (v ++ [i])) lam s) (fun _ => 1) β
  simp only [mul_one] at hp
  rw [condLev_congr (Y' := fun J => Ysh (X \ subtree X (v ++ [i])) lam s
      (J \ subtree X (v ++ [i]))) (fun I => ysh_O i hX hs (cfg_sub I)), hp]
  have hT : ∀ x ∈ subtree X (v ++ [i]), 0 < lam x := fun x hx => hlam x (subtree_sub X _ hx)
  have hβT : β ∩ subtree X (v ++ [i]) ⊆ level (subtree X (v ++ [i])) l := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := mem_inter.1 hγ
    exact mem_level.2 ⟨h2, (mem_level.1 (hβ h1)).2⟩
  rw [show condLev (subtree X (v ++ [i])) lam l (fun _ => (1 : ℝ))
      (β ∩ subtree X (v ++ [i])) = 1 from condLev_lev hT (fun _ => 1) hβT, mul_one]

end Ysh

end CritFPTAS.SCHeat.H6R

namespace CritFPTAS.SCHeat.H6R

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- The frozen statement of `h3`, at a fixed alphabet. -/
def H3At (α : Type u) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Finset (List α)) (lam : List α → ℝ) (_hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ)
    (β : Finset (List α)) (_hβ : β ⊆ level S l) (v : List α) (_hv : v ∈ S)
    (_hvl : v.length < l),
    Hrat S lam l β v =
      1 / (1 - occMsg S lam v + occMsg S lam v * ∏ i, Hrat S lam l β (v ++ [i]))

variable {α : Type u} [Fintype α] [DecidableEq α]

section Density

variable {S : Finset (List α)} {lam : List α → ℝ}

lemma Hrat_nonneg (hlam : ∀ x ∈ S, 0 < lam x) (l : ℕ) (β : Finset (List α)) (c : List α) :
    0 ≤ Hrat S lam l β c :=
  div_nonneg (sub_nonneg.2 (postMsg_le_one hlam l β c)) (sub_nonneg.2 (occMsg_le_one hlam c))

/-- The denominator of (H3) is positive. -/
lemma h3_den_pos (hlam : ∀ x ∈ S, 0 < lam x) {l : ℕ} (β : Finset (List α)) {u : List α}
    (hu : u ∈ S) :
    0 < 1 - occMsg S lam u + occMsg S lam u * ∏ i, Hrat S lam l β (u ++ [i]) := by
  have h1 := occMsg_lt_one hlam hu
  have h2 := occMsg_nonneg hlam u
  have h3 : 0 ≤ ∏ i, Hrat S lam l β (u ++ [i]) := prod_nonneg fun i _ => Hrat_nonneg hlam l β _
  nlinarith

lemma Hrat_pos (H3 : H3At α) (hlam : ∀ x ∈ S, 0 < lam x) {l : ℕ} {β : Finset (List α)}
    (hβ : β ⊆ level S l) {u : List α} (hu : u ∈ S) (hul : u.length < l) :
    0 < Hrat S lam l β u := by
  rw [H3 S lam (fun x hx => (hlam x hx).le) l β hβ u hu hul]
  exact one_div_pos.2 (h3_den_pos hlam β hu)

lemma lev_insert_of_ne {l : ℕ} {u : List α} (hul : u.length ≠ l) (J : Finset (List α)) :
    lev l (insert u J) = lev l J := by
  unfold lev; rw [filter_insert, if_neg hul]

lemma hcE_sub_eq_of_notMem (l : ℕ) {u : List α} (hu : u ∉ S)
    (φ : Finset (List α) → ℝ) :
    hcE (sub0 S u) lam (fun J => φ (lev l J)) =
      hcE (subtree S u) lam (fun J => φ (lev l J) * Hrat S lam l (lev l J) u) := by
  have huT : u ∉ subtree S u := fun h => hu (subtree_sub S u h)
  rw [show sub0 S u = subtree S u from erase_eq_of_notMem huT]
  refine hcE_congr' fun I => ?_
  rw [Hrat_notMem (lev_le_level ((cfg_sub I).trans (subtree_sub S u))) hu, mul_one]

/-- The product density of the children: `E_{children vacant}[φ] = E_⊗[φ ∏ H_c]`. -/
lemma density_children (Hc : CfgSplitAt α) (hlam : ∀ x ∈ S, 0 < lam x) (l : ℕ) (u : List α)
    (hD : ∀ (i : α) (φ : Finset (List α) → ℝ),
      hcE (sub0 S (u ++ [i])) lam (fun J => φ (lev l J)) =
        hcE (subtree S (u ++ [i])) lam
          (fun J => φ (lev l J) * Hrat S lam l (lev l J) (u ++ [i]))) :
    ∀ (A : Finset α) (φ : Finset (List α) → ℝ),
      hcE (RA (sub1 S u) u A) lam (fun J => φ (lev l J)) =
        hcE (RA (sub0 S u) u A) lam
          (fun J => φ (lev l J) * ∏ k ∈ A, Hrat S lam l (lev l J) (u ++ [k])) := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro φ
    rw [RA_empty, RA_empty]
    exact hcE_congr' fun I => by rw [prod_empty, mul_one]
  | insert i A hi ih =>
    intro φ
    have hc1 : u ++ [i] = [] ∨ (u ++ [i]).dropLast ∉ RA (sub1 S u) u (insert i A) :=
      Or.inr (by rw [dropLast_child]; exact notMem_of_strict (RA_strict _))
    have hc0 : u ++ [i] = [] ∨ (u ++ [i]).dropLast ∉ RA (sub0 S u) u (insert i A) :=
      Or.inr (by rw [dropLast_child]; exact notMem_of_strict (RA_strict _))
    rw [fubE' Hc _ _ hc1, fubE' Hc _ _ hc0, RA_sdiff _ _ hi, RA_sdiff _ _ hi,
      RA_subtree _ _ (mem_insert_self i A), RA_subtree _ _ (mem_insert_self i A),
      subtree_sub1, subtree_sub0 S (List.prefix_append u [i]) (by simp)]
    set ψ : Finset (List α) → ℝ := fun β' => hcE (subtree S (u ++ [i])) lam
      (fun J => φ (β' ∪ lev l J) * Hrat S lam l (lev l J) (u ++ [i])) with hψ
    have hL : ∀ I : Cfg (RA (sub1 S u) u A),
        hcE (sub0 S (u ++ [i])) lam (fun J => φ (lev l (I.1 ∪ J))) = ψ (lev l I.1) := by
      intro I
      simp only [lev_union]
      exact hD i (fun β => φ (lev l I.1 ∪ β))
    have hR : ∀ I : Cfg (RA (sub0 S u) u A),
        hcE (subtree S (u ++ [i])) lam (fun J => φ (lev l (I.1 ∪ J)) *
          ∏ k ∈ insert i A, Hrat S lam l (lev l (I.1 ∪ J)) (u ++ [k])) =
        ψ (lev l I.1) * ∏ k ∈ A, Hrat S lam l (lev l I.1) (u ++ [k]) := by
      intro I
      rw [hψ, mul_comm, ← hcE_mul_left]
      refine hcE_congr' fun J => ?_
      have hIc : ∀ s ∈ lev l I.1, ¬ (u ++ [i]) <+: s := by
        intro s hs hcs
        obtain ⟨-, k, hk, hks⟩ := mem_RA.1 (cfg_sub I (lev_sub l _ hs))
        have := pre_child_eq hks hcs
        subst this; exact hi hk
      have hJc : ∀ s ∈ lev l J.1, (u ++ [i]) <+: s := fun s hs =>
        (mem_subtree.1 (cfg_sub J (lev_sub l _ hs))).2
      rw [lev_union, prod_insert hi]
      have e1 : Hrat S lam l (lev l I.1 ∪ lev l J.1) (u ++ [i]) =
          Hrat S lam l (lev l J.1) (u ++ [i]) := Hrat_local fun s hs => by
        rw [mem_union]; exact ⟨fun h => h.resolve_left fun h' => hIc s h' hs, Or.inr⟩
      have e2 : ∀ k ∈ A, Hrat S lam l (lev l I.1 ∪ lev l J.1) (u ++ [k]) =
          Hrat S lam l (lev l I.1) (u ++ [k]) := fun k hk => Hrat_local fun s hs => by
        rw [mem_union]
        refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
        have := pre_child_eq hs (hJc s h')
        subst this; exact hi hk
      rw [e1, prod_congr rfl e2]
      ring
    rw [hcE_congr' (X := RA (sub1 S u) u A) (ψ := fun I => ψ (lev l I)) hL,
      hcE_congr' (X := RA (sub0 S u) u A)
        (ψ := fun I => ψ (lev l I) * ∏ k ∈ A, Hrat S lam l (lev l I) (u ++ [k])) hR]
    exact ih ψ

/-- **The density of the parent law** relative to the product law of the children:
`E_⊗[φ(B)] = E_v[φ(B)·H_v(B)]` (heat.md §1: "the density of the data under the parent law is
`H_v^{-1}`"), at every vertex on or above the observation level. -/
lemma density (Hc : CfgSplitAt α) (H3 : H3At α) (hlam : ∀ x ∈ S, 0 < lam x) (l : ℕ) :
    ∀ (h : ℕ) (u : List α), u.length ≤ l → l - u.length = h →
      ∀ φ : Finset (List α) → ℝ,
        hcE (sub0 S u) lam (fun J => φ (lev l J)) =
          hcE (subtree S u) lam (fun J => φ (lev l J) * Hrat S lam l (lev l J) u) := by
  intro h
  induction h with
  | zero =>
    intro u hul hh φ
    have hul' : u.length = l := by omega
    by_cases hu : u ∈ S
    · have hT : ∀ x ∈ subtree S u, 0 < lam x := fun x hx => hlam x (subtree_sub S u hx)
      have h0 : ∀ x ∈ sub0 S u, 0 < lam x := fun x hx => hT x (mem_of_mem_erase hx)
      have hq := occMsg_lt_one hlam hu
      rw [hcE_const' h0 (φ ∅) fun I => by
        congr 1
        apply eq_empty_of_forall_notMem
        intro γ hγ
        have h1 := (mem_filter.1 hγ).2
        have h2 := (sub0_strict S u γ (cfg_sub I (lev_sub l _ hγ))).2
        omega]
      have key : ∀ I : Cfg (subtree S u), φ (lev l I.1) * Hrat S lam l (lev l I.1) u =
          φ ∅ / (1 - occMsg S lam u) - φ ∅ / (1 - occMsg S lam u) * ind u I.1 := by
        intro I
        have hlev : lev l I.1 = if u ∈ I.1 then {u} else ∅ := by
          ext γ
          simp only [lev, mem_filter]
          split_ifs with hm
          · rw [mem_singleton]
            constructor
            · rintro ⟨h1, h2⟩
              exact ((mem_subtree.1 (cfg_sub I h1)).2.eq_of_length (by rw [h2, hul'])).symm
            · rintro rfl; exact ⟨hm, hul'⟩
          · simp only [notMem_empty, iff_false, not_and]
            intro h1 h2
            have := ((mem_subtree.1 (cfg_sub I h1)).2.eq_of_length (by rw [h2, hul'])).symm
            exact hm (this ▸ h1)
        rw [hlev]
        unfold Hrat postMsg
        rw [if_pos hul']
        by_cases hm : u ∈ I.1
        · simp only [hm, if_true, ind, mem_singleton_self]; ring
        · simp only [hm, if_false, ind, notMem_empty]; ring
      rw [hcE_congr' (ψ := fun J => φ ∅ / (1 - occMsg S lam u) -
          φ ∅ / (1 - occMsg S lam u) * ind u J) key, hcE_sub, hcE_const' hT _ (fun _ => rfl),
        hcE_mul_left]
      change _ = φ ∅ / (1 - occMsg S lam u) - φ ∅ / (1 - occMsg S lam u) * occMsg S lam u
      have hq0 : 1 - occMsg S lam u ≠ 0 := by linarith
      field_simp
    · exact hcE_sub_eq_of_notMem l hu φ
  | succ h ih =>
    intro u hul hh φ
    have hul' : u.length < l := by omega
    by_cases hu : u ∈ S
    · have hT : ∀ x ∈ subtree S u, 0 < lam x := fun x hx => hlam x (subtree_sub S u hx)
      rw [hcE_root_split hlam hu _ (fun J => by rw [lev_insert_of_ne hul'.ne])]
      have hD : ∀ (i : α) (φ : Finset (List α) → ℝ),
          hcE (sub0 S (u ++ [i])) lam (fun J => φ (lev l J)) =
            hcE (subtree S (u ++ [i])) lam
              (fun J => φ (lev l J) * Hrat S lam l (lev l J) (u ++ [i])) :=
        fun i => ih (u ++ [i]) (by simp; omega) (by simp; omega)
      have hM := density_children Hc hlam l u hD univ
        (fun β => φ β * Hrat S lam l β u)
      rw [RA_univ (fun γ hγ => sub0_strict S u γ (sub1_sub_sub0 S u hγ)),
        RA_univ (sub0_strict S u)] at hM
      rw [hM, ← hcE_mul_left, ← hcE_mul_left, ← hcE_add]
      refine hcE_congr' fun I => ?_
      have hβ : lev l I.1 ⊆ level S l :=
        lev_le_level ((cfg_sub I).trans ((erase_subset _ _).trans (subtree_sub S u)))
      have hH := H3 S lam (fun x hx => (hlam x hx).le) l (lev l I.1) hβ u hu hul'
      have hden := h3_den_pos (l := l) hlam (lev l I.1) hu
      rw [hH]
      field_simp
    · exact hcE_sub_eq_of_notMem l hu φ

/-- The inverse density, strictly above the observation level. -/
lemma density_inv (Hc : CfgSplitAt α) (H3 : H3At α) (hlam : ∀ x ∈ S, 0 < lam x) (l : ℕ) {u : List α} (hu : u ∈ S)
    (hul : u.length < l) (φ : Finset (List α) → ℝ) :
    hcE (subtree S u) lam (fun J => φ (lev l J)) =
      hcE (sub0 S u) lam (fun J => φ (lev l J) / Hrat S lam l (lev l J) u) := by
  rw [density Hc H3 hlam l (l - u.length) u hul.le rfl (fun β => φ β / Hrat S lam l β u)]
  refine hcE_congr' fun I => ?_
  have hβ : lev l I.1 ⊆ level S l := lev_le_level ((cfg_sub I).trans (subtree_sub S u))
  have := Hrat_pos H3 hlam hβ hu hul
  field_simp

end Density

end CritFPTAS.SCHeat.H6R

namespace CritFPTAS.SCHeat.H6R

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

variable {α : Type u} [Fintype α] [DecidableEq α]

/-! ### Representations -/

/-- A representation of a test `f` of the level-`l` data by the level innovations of `X`, with
coefficients omitting their own spin and bounded by `B`. -/
def Rep (X : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (f : Finset (List α) → ℝ)
    (B : List α → ℝ) : Prop :=
  ∃ a : List α → Finset (List α) → ℝ,
    (∀ β ⊆ level X l, f β = ∑ s ∈ level X l, a s (β.erase s) * condLev X lam l (Ysh X lam s) β) ∧
    (∀ β ⊆ level X l, ∀ s ∈ level X l, |a s (β.erase s)| ≤ B s)

/-- The coefficient bound `C Λ d^{-m} exp(K Σ_{t∈T} θ^∞(s|_t))`. -/
def bnd (d : ℕ) (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (C K Λ : ℝ) (m : ℕ)
    (T : Finset ℕ) (s : List α) : ℝ :=
  C * Λ * ((d : ℝ)⁻¹) ^ m * Real.exp (K * ∑ t ∈ T, thetaInf d S lam l (s.take t))

lemma bnd_nonneg (d : ℕ) (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) {C K Λ : ℝ}
    (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (m : ℕ) (T : Finset ℕ) (s : List α) :
    0 ≤ bnd d S lam l C K Λ m T s := by
  unfold bnd; positivity

lemma bnd_child (d : ℕ) (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (C K Λ : ℝ)
    (v : List α) (i : α) (s : List α) :
    bnd d S lam l C K Λ (l - (v ++ [i]).length) (Ico (v ++ [i]).length l) s =
      bnd d S lam l C K Λ (l - v.length - 1) (Ioo v.length l) s := by
  rw [List.length_append, List.length_singleton, Nat.sub_add_eq,
    Finset.Ico_add_one_left_eq_Ioo]

/-- Form (ii) at `v`, with the natural constants. -/
def RepII (d : ℕ) (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (C K : ℝ) (v : List α) :
    Prop :=
  ∀ Λ : ℝ, 0 ≤ Λ → ∀ f : Finset (List α) → ℝ,
    (∀ β β', β ⊆ level (subtree S v) l → β' ⊆ level (subtree S v) l →
      |f β - f β'| ≤ Λ * |Hrat S lam l β v - Hrat S lam l β' v|) →
    hcE (subtree S v) lam (fun J => f (lev l J)) = 0 →
    Rep (subtree S v) lam l f (bnd d S lam l C K Λ (l - v.length) (Ico v.length l))

/-- Form (i) at `v`, with the natural constants (one factor `d` above the frozen form). -/
def RepI (d : ℕ) (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (C K : ℝ) (v : List α) :
    Prop :=
  ∀ Λ : ℝ, 0 ≤ Λ → ∀ G : Finset (List α) → ℝ,
    (∀ (i : α) (β β' : Finset (List α)), β ⊆ level (sub0 S v) l → β' ⊆ level (sub0 S v) l →
      (∀ s : List α, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
      |G β - G β'| ≤ Λ * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|) →
    hcE (sub0 S v) lam (fun J => G (lev l J)) = 0 →
    Rep (sub0 S v) lam l G (bnd d S lam l C K Λ (l - v.length - 1) (Ioo v.length l))

lemma RA_mono (Y : Finset (List α)) (v : List α) {A B : Finset α} (h : A ⊆ B) :
    RA Y v A ⊆ RA Y v B := fun γ hγ => by
  obtain ⟨h1, i, hi, h2⟩ := mem_RA.1 hγ
  exact mem_RA.2 ⟨h1, i, h hi, h2⟩

lemma level_mono {X Y : Finset (List α)} (h : X ⊆ Y) (l : ℕ) : level X l ⊆ level Y l :=
  fun _ hγ => mem_level.2 ⟨h (mem_level.1 hγ).1, (mem_level.1 hγ).2⟩

/-! ### Form (i) from form (ii) at the children: the Doob splitting over the children -/

section Doob

variable {d : ℕ} {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ} {C K : ℝ}

/-- Combining the representation of the average over the data under `c` with the
representations of the Doob differences under `c`. -/
lemma rep_combine (Hc : CfgSplitAt α) {X : Finset (List α)} {v : List α} (i : α)
    (hXs : ∀ γ ∈ X, v <+: γ ∧ v.length < γ.length) (hXpos : ∀ x ∈ X, 0 < lam x)
    (G Gb : Finset (List α) → ℝ) (b : List α → Finset (List α) → ℝ)
    (a : Finset (List α) → List α → Finset (List α) → ℝ) (B : List α → ℝ)
    (hb1 : ∀ β ⊆ level (X \ subtree X (v ++ [i])) l, Gb β =
      ∑ s ∈ level (X \ subtree X (v ++ [i])) l, b s (β.erase s) *
        condLev (X \ subtree X (v ++ [i])) lam l (Ysh (X \ subtree X (v ++ [i])) lam s) β)
    (hb2 : ∀ β ⊆ level (X \ subtree X (v ++ [i])) l,
      ∀ s ∈ level (X \ subtree X (v ++ [i])) l, |b s (β.erase s)| ≤ B s)
    (ha1 : ∀ β' ⊆ level (X \ subtree X (v ++ [i])) l, ∀ β ⊆ level (subtree X (v ++ [i])) l,
      G (β' ∪ β) - Gb β' = ∑ s ∈ level (subtree X (v ++ [i])) l, a β' s (β.erase s) *
        condLev (subtree X (v ++ [i])) lam l (Ysh (subtree X (v ++ [i])) lam s) β)
    (ha2 : ∀ β' ⊆ level (X \ subtree X (v ++ [i])) l, ∀ β ⊆ level (subtree X (v ++ [i])) l,
      ∀ s ∈ level (subtree X (v ++ [i])) l, |a β' s (β.erase s)| ≤ B s) :
    Rep X lam l G B := by
  have hβO : ∀ β ⊆ level X l, β \ subtree X (v ++ [i]) ⊆ level (X \ subtree X (v ++ [i])) l := by
    intro β hβ γ hγ
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hγ
    exact mem_level.2 ⟨mem_sdiff.2 ⟨(mem_level.1 (hβ h1)).1, h2⟩, (mem_level.1 (hβ h1)).2⟩
  have hβT : ∀ β ⊆ level X l, β ∩ subtree X (v ++ [i]) ⊆ level (subtree X (v ++ [i])) l := by
    intro β hβ γ hγ
    obtain ⟨h1, h2⟩ := mem_inter.1 hγ
    exact mem_level.2 ⟨h2, (mem_level.1 (hβ h1)).2⟩
  have hsub : ∀ s ∈ X, (v ++ [i] <+: s ↔ s ∈ subtree X (v ++ [i])) := fun s hs =>
    ⟨fun h => mem_subtree.2 ⟨hs, h⟩, fun h => (mem_subtree.1 h).2⟩
  have hTe : ∀ β : Finset (List α), ∀ s ∈ subtree X (v ++ [i]),
      (β.erase s) \ subtree X (v ++ [i]) = β \ subtree X (v ++ [i]) ∧
        (β.erase s) ∩ subtree X (v ++ [i]) = (β ∩ subtree X (v ++ [i])).erase s := by
    intro β s hs
    refine ⟨?_, erase_inter _ _ _⟩
    ext γ; simp only [mem_sdiff, mem_erase]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨fun he => h' (he ▸ hs), h⟩, h'⟩
  refine ⟨fun s γ => if v ++ [i] <+: s then a (γ \ subtree X (v ++ [i])) s
      (γ ∩ subtree X (v ++ [i])) else b s (γ \ subtree X (v ++ [i])),
    fun β hβ => ?_, fun β hβ s hs => ?_⟩
  · have e1 : G β = Gb (β \ subtree X (v ++ [i])) +
        (G ((β \ subtree X (v ++ [i])) ∪ (β ∩ subtree X (v ++ [i]))) -
          Gb (β \ subtree X (v ++ [i]))) := by rw [sdiff_union_inter]; ring
    rw [e1, ha1 _ (hβO β hβ) _ (hβT β hβ), hb1 _ (hβO β hβ), level_split X (v ++ [i]) l,
      sum_union (level_disj X (v ++ [i]) l)]
    congr 1
    · refine sum_congr rfl fun s hs => ?_
      have hsO : s ∈ X \ subtree X (v ++ [i]) := (mem_level.1 hs).1
      have hnc : ¬ v ++ [i] <+: s := fun h =>
        (mem_sdiff.1 hsO).2 ((hsub s (mem_sdiff.1 hsO).1).1 h)
      dsimp only
      rw [if_neg hnc, erase_sdiff_comm, condLev_O Hc i hXs hXpos l hsO hβ]
    · refine sum_congr rfl fun s hs => ?_
      have hsT : s ∈ subtree X (v ++ [i]) := (mem_level.1 hs).1
      dsimp only
      rw [if_pos (mem_subtree.1 hsT).2, (hTe β s hsT).1, (hTe β s hsT).2,
        condLev_T Hc i hXs hXpos l hsT hβ]
  · dsimp only
    by_cases hcs : v ++ [i] <+: s
    · have hsT : s ∈ subtree X (v ++ [i]) := (hsub s (mem_level.1 hs).1).1 hcs
      rw [if_pos hcs, (hTe β s hsT).1, (hTe β s hsT).2]
      exact ha2 _ (hβO β hβ) _ (hβT β hβ) s (mem_level.2 ⟨hsT, (mem_level.1 hs).2⟩)
    · have hsO : s ∈ level (X \ subtree X (v ++ [i])) l :=
        mem_level.2 ⟨mem_sdiff.2 ⟨(mem_level.1 hs).1, fun h => hcs (mem_subtree.1 h).2⟩,
          (mem_level.1 hs).2⟩
      rw [if_neg hcs, erase_sdiff_comm]
      exact hb2 _ (hβO β hβ) s hsO

lemma repQ (Hc : CfgSplitAt α) (hlam : ∀ x ∈ S, 0 < lam x) (hC : 0 ≤ C) (v : List α)
    (hII : ∀ i : α, RepII d S lam l C K (v ++ [i])) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∀ (A : Finset α) (G : Finset (List α) → ℝ),
      (∀ i ∈ A, ∀ β β', β ⊆ level (RA (sub0 S v) v A) l → β' ⊆ level (RA (sub0 S v) v A) l →
        (∀ s, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
        |G β - G β'| ≤ Λ * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|) →
      hcE (RA (sub0 S v) v A) lam (fun J => G (lev l J)) = 0 →
      Rep (RA (sub0 S v) v A) lam l G
        (bnd d S lam l C K Λ (l - v.length - 1) (Ioo v.length l)) := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro G _ hG0
    rw [RA_empty] at hG0 ⊢
    have hlev0 : level (∅ : Finset (List α)) l = ∅ := filter_empty _
    have hG : G ∅ = 0 := by
      have h := hcE_const' (X := (∅ : Finset (List α))) (lam := lam)
        (φ := fun J => G (lev l J)) (fun x hx => absurd hx (notMem_empty x)) (G ∅)
        (fun I => by
          have hI : I.1 = ∅ := subset_empty.1 (cfg_sub I)
          simp only [hI, lev, filter_empty])
      rw [← h]; exact hG0
    refine ⟨fun _ _ => 0, fun β hβ => ?_, fun β _ s hs => ?_⟩
    · have hβ0 : β = ∅ := subset_empty.1 (by simpa [hlev0] using hβ)
      rw [hlev0, hβ0, sum_empty, hG]
    · rw [hlev0] at hs; exact absurd hs (notMem_empty s)
  | insert i A hi ih =>
    intro G hG hG0
    set X := RA (sub0 S v) v (insert i A) with hXdef
    set c := v ++ [i] with hcdef
    have hXs : ∀ γ ∈ X, v <+: γ ∧ v.length < γ.length := RA_strict _
    have hXS : X ⊆ S := (RA_sub _ _ _).trans ((erase_subset _ _).trans (subtree_sub S v))
    have hXpos : ∀ x ∈ X, 0 < lam x := fun x hx => hlam x (hXS hx)
    have hc : c = [] ∨ c.dropLast ∉ X := Or.inr (by
      rw [hcdef, dropLast_child]; exact notMem_of_strict hXs)
    have hT : subtree X c = subtree S c := by
      rw [hXdef, RA_subtree _ _ (mem_insert_self i A), hcdef,
        subtree_sub0 S (List.prefix_append v [i]) (by simp)]
    have hO : X \ subtree X c = RA (sub0 S v) v A := RA_sdiff _ _ hi
    have hOX : RA (sub0 S v) v A ⊆ X := RA_mono _ _ (subset_insert i A)
    have hTX : subtree S c ⊆ X := hT ▸ subtree_sub X c
    -- data under `c` and data under the other children
    have hOc : ∀ s ∈ RA (sub0 S v) v A, ¬ c <+: s := by
      intro s hs hcs
      obtain ⟨-, k, hk, hks⟩ := mem_RA.1 hs
      have := pre_child_eq hks hcs
      subst this; exact hi hk
    have hTc : ∀ s ∈ subtree S c, c <+: s := fun s hs => (mem_subtree.1 hs).2
    -- the average over the data under `c`
    set Gb : Finset (List α) → ℝ :=
      fun β' => hcE (subtree S c) lam (fun J => G (β' ∪ lev l J)) with hGb
    have hTpos : ∀ x ∈ subtree S c, 0 < lam x := fun x hx => hlam x (subtree_sub S c hx)
    have hOpos : ∀ x ∈ RA (sub0 S v) v A, 0 < lam x := fun x hx => hXpos x (hOX hx)
    -- (a) the average is centred
    have hGb0 : hcE (RA (sub0 S v) v A) lam (fun J => Gb (lev l J)) = 0 := by
      rw [← hG0, fubE' Hc X c hc, hO, hT]
      exact hcE_congr' fun I => by simp only [hGb, lev_union]
    -- (b) the average has the partial Lipschitz bounds
    have hGbL : ∀ j ∈ A, ∀ β β', β ⊆ level (RA (sub0 S v) v A) l →
        β' ⊆ level (RA (sub0 S v) v A) l → (∀ s, ¬ (v ++ [j]) <+: s → (s ∈ β ↔ s ∈ β')) →
        |Gb β - Gb β'| ≤ Λ * |Hrat S lam l β (v ++ [j]) - Hrat S lam l β' (v ++ [j])| := by
      intro j hj β β' hβ hβ' hag
      rw [hGb, ← hcE_sub]
      refine abs_hcE_le hTpos fun J => ?_
      have hJl : lev l J.1 ⊆ level X l := (lev_cfg_le l J).trans (level_mono hTX l)
      have hJc : ∀ s ∈ lev l J.1, c <+: s := fun s hs => hTc s (cfg_sub J (lev_sub l _ hs))
      have hloc : ∀ γ : Finset (List α), (∀ s ∈ γ, ¬ c <+: s) →
          Hrat S lam l (γ ∪ lev l J.1) (v ++ [j]) = Hrat S lam l γ (v ++ [j]) := by
        intro γ hγ
        refine Hrat_local fun s hs => ?_
        rw [mem_union]
        refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
        have := pre_child_eq hs (hJc s h')
        subst this; exact hi hj
      have hβc : ∀ s ∈ β, ¬ c <+: s := fun s hs => hOc s (mem_level.1 (hβ hs)).1
      have hβ'c : ∀ s ∈ β', ¬ c <+: s := fun s hs => hOc s (mem_level.1 (hβ' hs)).1
      have := hG j (mem_insert_of_mem hj) (β ∪ lev l J.1) (β' ∪ lev l J.1)
        (union_subset (hβ.trans (level_mono hOX l)) hJl)
        (union_subset (hβ'.trans (level_mono hOX l)) hJl)
        (fun s hs => by rw [mem_union, mem_union, hag s hs])
      rwa [hloc β hβc, hloc β' hβ'c] at this
    -- (c) the representation of the average
    obtain ⟨b, hb1, hb2⟩ := ih Gb hGbL hGb0
    -- (d) the representation of each Doob difference at `c`
    have hd : ∀ β' : Finset (List α), ∃ a : List α → Finset (List α) → ℝ,
        β' ⊆ level (RA (sub0 S v) v A) l →
          (∀ β ⊆ level (subtree S c) l, G (β' ∪ β) - Gb β' =
            ∑ s ∈ level (subtree S c) l, a s (β.erase s) *
              condLev (subtree S c) lam l (Ysh (subtree S c) lam s) β) ∧
          (∀ β ⊆ level (subtree S c) l, ∀ s ∈ level (subtree S c) l,
            |a s (β.erase s)| ≤ bnd d S lam l C K Λ (l - v.length - 1) (Ioo v.length l) s) := by
      intro β'
      by_cases hβ' : β' ⊆ level (RA (sub0 S v) v A) l
      · have hβ'c : ∀ s ∈ β', ¬ c <+: s := fun s hs => hOc s (mem_level.1 (hβ' hs)).1
        have hloc : ∀ γ : Finset (List α), (∀ s ∈ γ, c <+: s) →
            Hrat S lam l (β' ∪ γ) c = Hrat S lam l γ c := fun γ _ => Hrat_local fun s hs => by
          rw [mem_union]; exact ⟨fun h => h.resolve_left fun h' => hβ'c s h' hs, Or.inr⟩
        have hlip : ∀ β₁ β₂, β₁ ⊆ level (subtree S c) l → β₂ ⊆ level (subtree S c) l →
            |(G (β' ∪ β₁) - Gb β') - (G (β' ∪ β₂) - Gb β')| ≤
              Λ * |Hrat S lam l β₁ c - Hrat S lam l β₂ c| := by
          intro β₁ β₂ h₁ h₂
          have hc₁ : ∀ s ∈ β₁, c <+: s := fun s hs => hTc s (mem_level.1 (h₁ hs)).1
          have hc₂ : ∀ s ∈ β₂, c <+: s := fun s hs => hTc s (mem_level.1 (h₂ hs)).1
          rw [sub_sub_sub_cancel_right, ← hloc β₁ hc₁, ← hloc β₂ hc₂]
          refine hG i (mem_insert_self i A) _ _
            (union_subset (hβ'.trans (level_mono hOX l)) (h₁.trans (level_mono hTX l)))
            (union_subset (hβ'.trans (level_mono hOX l)) (h₂.trans (level_mono hTX l)))
            fun s hs => ?_
          rw [mem_union, mem_union]
          exact ⟨fun h => h.imp_right fun h' => absurd (hc₁ s h') hs,
            fun h => h.imp_right fun h' => absurd (hc₂ s h') hs⟩
        have hcen : hcE (subtree S c) lam (fun J => G (β' ∪ lev l J) - Gb β') = 0 := by
          rw [hcE_sub, hcE_const' (φ := fun _ => Gb β') hTpos (Gb β') fun _ => rfl, hGb, sub_self]
        obtain ⟨a, ha1, ha2⟩ := hII i Λ hΛ (fun β => G (β' ∪ β) - Gb β') hlip hcen
        refine ⟨a, fun _ => ⟨ha1, fun β hβ s hs => ?_⟩⟩
        have := ha2 β hβ s hs
        rwa [bnd_child] at this
      · exact ⟨fun _ _ => 0, fun h => absurd h hβ'⟩
    choose a ha using hd
    -- (e) the combined representation
    rw [← hO] at hb1 hb2
    rw [← hO, ← hT] at ha
    exact rep_combine Hc i hXs hXpos G Gb b a _ hb1 hb2
      (fun β' hβ' => (ha β' hβ').1) (fun β' hβ' => (ha β' hβ').2)

/-- **Form (i)** at `v` from form (ii) at its children. -/
lemma repI_of (Hc : CfgSplitAt α) (hlam : ∀ x ∈ S, 0 < lam x) (hC : 0 ≤ C) (v : List α)
    (hII : ∀ i : α, RepII d S lam l C K (v ++ [i])) : RepI d S lam l C K v := by
  intro Λ hΛ G hG hG0
  have hQ := repQ Hc hlam hC v hII hΛ univ G
  rw [RA_univ (sub0_strict S v)] at hQ
  exact hQ (fun i _ => hG i) hG0

end Doob

end CritFPTAS.SCHeat.H6R

namespace CritFPTAS.SCHeat.H6R

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- The frozen statement of `h5_ident`, at a fixed alphabet. -/
def H5At (α : Type u) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Finset (List α)) (lam : List α → ℝ) (_hlam : ∀ v ∈ S, 0 < lam v) (l : ℕ)
    (s : List α) (_hs : s ∈ level S l) (A g : Finset (List α) → ℝ),
    hcE S lam (fun J => A ((lev l J).erase s) * Ysh S lam s J * g (lev l J)) =
      (1 - occMsg S lam s) * hcE S lam (fun J => ind s J * A ((lev l J).erase s) *
        (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s)))

variable {α : Type u} [Fintype α] [DecidableEq α]

section Transfer

variable {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ}

lemma level_sub0 {v : List α} (hvl : v.length < l) :
    level (sub0 S v) l = level (subtree S v) l := by
  ext γ; simp only [mem_level, mem_erase]
  constructor
  · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨fun he => by rw [he] at h'; omega, h⟩, h'⟩

lemma occMsg_sub0 {v s : List α} (hvs : v.length < s.length) :
    occMsg (sub0 S v) lam s = occMsg (subtree S v) lam s := by
  refine occMsg_eq_of_subtree ?_
  ext γ; simp only [mem_subtree, mem_erase]
  constructor
  · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨⟨fun he => ?_, h⟩, h'⟩
    have := h'.length_le; rw [he] at this; omega

lemma ysh_sub0 {v s : List α} (hvs : v.length < s.length) :
    Ysh (sub0 S v) lam s = Ysh (subtree S v) lam s := by
  funext J; unfold Ysh; rw [occMsg_sub0 hvs]

lemma ind_lev {s : List α} (hs : s.length = l) (J : Finset (List α)) :
    ind s J = ind s (lev l J) := by
  unfold ind lev; simp only [mem_filter, hs, and_true]

/-- The (H5) transfer of one term from the product law to the parent law. -/
lemma transfer_one (Hc : CfgSplitAt α) (H3 : H3At α) (H5 : H5At α) (hlam : ∀ x ∈ S, 0 < lam x) {v : List α} (hv : v ∈ S)
    (hvl : v.length < l) {s : List α} (hs : s ∈ level (subtree S v) l)
    (A g : Finset (List α) → ℝ) :
    hcE (sub0 S v) lam (fun J => A ((lev l J).erase s) *
        condLev (sub0 S v) lam l (Ysh (sub0 S v) lam s) (lev l J) * g (lev l J)) =
      hcE (subtree S v) lam (fun J => (A ((lev l J).erase s) *
        Hrat S lam l (insert s ((lev l J).erase s)) v) *
          condLev (subtree S v) lam l (Ysh (subtree S v) lam s) (lev l J) * g (lev l J)) := by
  have hP : ∀ x ∈ subtree S v, 0 < lam x := fun x hx => hlam x (subtree_sub S v hx)
  have hP0 : ∀ x ∈ sub0 S v, 0 < lam x := fun x hx => hP x (mem_of_mem_erase hx)
  have hsl : s.length = l := (mem_level.1 hs).2
  have hvs : v.length < s.length := by omega
  have hs0 : s ∈ level (sub0 S v) l := by rw [level_sub0 hvl]; exact hs
  -- the left side
  have hL : hcE (sub0 S v) lam (fun J => A ((lev l J).erase s) *
      condLev (sub0 S v) lam l (Ysh (sub0 S v) lam s) (lev l J) * g (lev l J)) =
      (1 - occMsg (sub0 S v) lam s) * hcE (sub0 S v) lam (fun J => ind s J *
        A ((lev l J).erase s) * (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s))) := by
    rw [← H5 (sub0 S v) lam hP0 l s hs0 A g]
    exact (hcE_congr' fun I => by ring).trans ((tower hP0 l (fun β => A (β.erase s) * g β)
      (Ysh (sub0 S v) lam s)).trans (hcE_congr' fun I => by ring))
  -- the right side
  have hR : hcE (subtree S v) lam (fun J => (A ((lev l J).erase s) *
      Hrat S lam l (insert s ((lev l J).erase s)) v) *
        condLev (subtree S v) lam l (Ysh (subtree S v) lam s) (lev l J) * g (lev l J)) =
      (1 - occMsg (subtree S v) lam s) * hcE (subtree S v) lam (fun J => ind s J *
        (A ((lev l J).erase s) * Hrat S lam l (insert s ((lev l J).erase s)) v) *
          (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s))) := by
    rw [← H5 (subtree S v) lam hP l s hs (fun γ => A γ * Hrat S lam l (insert s γ) v) g]
    exact (hcE_congr' fun I => by ring).trans ((tower hP l
      (fun β => A (β.erase s) * Hrat S lam l (insert s (β.erase s)) v * g β)
      (Ysh (subtree S v) lam s)).trans (hcE_congr' fun I => by ring))
  rw [hL, hR, occMsg_sub0 hvs]
  congr 1
  -- the density of the parent law
  set φ : Finset (List α) → ℝ := fun β => ind s β * A (β.erase s) *
    (g (insert s (β.erase s)) - g (β.erase s)) with hφ
  rw [hcE_congr' (ψ := fun J => φ (lev l J)) (fun I => by simp only [hφ]; rw [← ind_lev hsl]),
    density Hc H3 hlam l (l - v.length) v hvl.le rfl φ]
  refine hcE_congr' fun I => ?_
  simp only [hφ]
  rw [← ind_lev hsl]
  by_cases hm : s ∈ I.1
  · have hml : s ∈ lev l I.1 := mem_filter.2 ⟨hm, hsl⟩
    simp only [ind, hm, if_true, insert_erase hml]; ring
  · simp only [ind, hm, if_false]; ring

/-- The (H5) transfer of a representation from the product law to the parent law. -/
lemma transfer (Hc : CfgSplitAt α) (H3 : H3At α) (H5 : H5At α) (hlam : ∀ x ∈ S, 0 < lam x) {v : List α} (hv : v ∈ S) (hvl : v.length < l)
    (f : Finset (List α) → ℝ) (a' : List α → Finset (List α) → ℝ)
    (hG : ∀ β ⊆ level (sub0 S v) l, f β / Hrat S lam l β v =
      ∑ s ∈ level (sub0 S v) l, a' s (β.erase s) *
        condLev (sub0 S v) lam l (Ysh (sub0 S v) lam s) β) :
    ∀ β ⊆ level (subtree S v) l, f β = ∑ s ∈ level (subtree S v) l,
      (a' s (β.erase s) * Hrat S lam l (insert s (β.erase s)) v) *
        condLev (subtree S v) lam l (Ysh (subtree S v) lam s) β := by
  have hP : ∀ x ∈ subtree S v, 0 < lam x := fun x hx => hlam x (subtree_sub S v hx)
  refine eq_of_tests hP l f _ fun g => ?_
  rw [density_inv Hc H3 hlam l hv hvl (fun β => f β * g β)]
  rw [hcE_congr' (ψ := fun J => ∑ s ∈ level (subtree S v) l, a' s ((lev l J).erase s) *
      condLev (sub0 S v) lam l (Ysh (sub0 S v) lam s) (lev l J) * g (lev l J)) (fun I => by
    have h := hG (lev l I.1) (lev_cfg_le l I)
    rw [level_sub0 hvl] at h
    rw [mul_div_right_comm, h, sum_mul])]
  rw [hcE_sum, hcE_congr' (ψ := fun J => ∑ s ∈ level (subtree S v) l,
      (a' s ((lev l J).erase s) * Hrat S lam l (insert s ((lev l J).erase s)) v) *
        condLev (subtree S v) lam l (Ysh (subtree S v) lam s) (lev l J) * g (lev l J))
      (fun I => by rw [sum_mul]), hcE_sum]
  exact sum_congr rfl fun s hs => transfer_one Hc H3 H5 hlam hv hvl hs _ g

end Transfer

/-! ### The factor bound (C-3 Lemma A(b)) -/

section Factor

lemma one_add_le_exp' (x : ℝ) : 1 + x ≤ Real.exp x := by
  have := Real.add_one_le_exp x; linarith

lemma factor_le {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : n ≤ d + 1) {c₁ θ : ℝ} (hc : 0 ≤ c₁)
    (hθ : 0 ≤ θ) :
    ((d : ℝ)⁻¹ + θ) * (1 + c₁ * θ) ^ n * (1 + 2 * c₁ * θ) * (1 + c₁ * θ) ≤
      (d : ℝ)⁻¹ * Real.exp ((d + c₁ * (d + 4)) * θ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 : (d : ℝ)⁻¹ + θ ≤ (d : ℝ)⁻¹ * Real.exp (d * θ) := by
    have := one_add_le_exp' (d * θ)
    calc (d : ℝ)⁻¹ + θ = (d : ℝ)⁻¹ * (1 + d * θ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hct : 0 ≤ c₁ * θ := mul_nonneg hc hθ
  have h2 : (1 + c₁ * θ) ^ n ≤ Real.exp (c₁ * θ * (d + 1)) := by
    calc (1 + c₁ * θ) ^ n ≤ (1 + c₁ * θ) ^ (d + 1) :=
          pow_le_pow_right₀ (by linarith) hn
      _ ≤ Real.exp (c₁ * θ) ^ (d + 1) :=
          pow_le_pow_left₀ (by linarith) (one_add_le_exp' _) _
      _ = Real.exp (c₁ * θ * (d + 1)) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h3 : 1 + 2 * c₁ * θ ≤ Real.exp (2 * c₁ * θ) := one_add_le_exp' _
  have h4 : 1 + c₁ * θ ≤ Real.exp (c₁ * θ) := one_add_le_exp' _
  have e : Real.exp ((d + c₁ * (d + 4)) * θ) =
      Real.exp (d * θ) * Real.exp (c₁ * θ * (d + 1)) * Real.exp (2 * c₁ * θ) *
        Real.exp (c₁ * θ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e]
  have p1 : 0 ≤ (d : ℝ)⁻¹ + θ := by positivity
  have p2 : 0 ≤ (1 + c₁ * θ) ^ n := by positivity
  calc ((d : ℝ)⁻¹ + θ) * (1 + c₁ * θ) ^ n * (1 + 2 * c₁ * θ) * (1 + c₁ * θ)
      ≤ ((d : ℝ)⁻¹ * Real.exp (d * θ)) * Real.exp (c₁ * θ * (d + 1)) *
          Real.exp (2 * c₁ * θ) * Real.exp (c₁ * θ) := by
        gcongr
    _ = _ := by ring

end Factor

/-! ### Bounds in terms of the defect `θ^∞(v)` -/

section Theta

variable {d : ℕ} {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ}

lemma theta_occ {v u : List α} (hu : u ∈ insert v (kids S v)) :
    |occMsg S lam u - (d : ℝ)⁻¹| ≤ thetaInf d S lam l v := by
  unfold thetaInf
  exact le_trans (le_max_left _ _) (le_sup' (fun u => max |occMsg S lam u - (d : ℝ)⁻¹|
      ((level S l).powerset.sup' (powerset_nonempty _)
        (fun β' => |postMsg S lam l β' u - (d : ℝ)⁻¹|))) hu)

lemma theta_post {v u : List α} (hu : u ∈ insert v (kids S v)) {β : Finset (List α)}
    (hβ : β ⊆ level S l) :
    |postMsg S lam l β u - (d : ℝ)⁻¹| ≤ thetaInf d S lam l v := by
  unfold thetaInf
  refine le_trans ?_ (le_sup' (fun u => max |occMsg S lam u - (d : ℝ)⁻¹|
      ((level S l).powerset.sup' (powerset_nonempty _)
        (fun β' => |postMsg S lam l β' u - (d : ℝ)⁻¹|))) hu)
  exact le_trans (le_sup' (fun β' => |postMsg S lam l β' u - (d : ℝ)⁻¹|) (mem_powerset.2 hβ))
    (le_max_right _ _)

lemma mem_kids {v : List α} {i : α} (h : v ++ [i] ∈ S) : v ++ [i] ∈ kids S v :=
  mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ i, h⟩, rfl⟩

lemma inv_one_sub_occ_le (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d)
    {u : List α} (hu : u ∈ S) : 1 / (1 - occMsg S lam u) ≤ 1 + lamc d := by
  have h1 := one_sub_occ_ge hlam hu
  have hq : 0 < 1 - occMsg S lam u := by have := occMsg_lt_one hlam hu; linarith
  have hl := hlam u hu
  rw [div_le_iff₀ hq]
  rw [div_le_iff₀ (by linarith)] at h1
  nlinarith [hhi u hu]

/-- `|H_u − 1| ≤ c₁θ` and `|H_u(β) − H_u(β')| ≤ c₁θ` with `c₁ = 2(1+λ_c)`. -/
lemma Hrat_theta (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d) {v u : List α}
    (hu : u ∈ insert v (kids S v)) (huS : u ∈ S) {β β' : Finset (List α)}
    (hβ : β ⊆ level S l) (hβ' : β' ⊆ level S l) :
    |Hrat S lam l β u - 1| ≤ 2 * (1 + lamc d) * thetaInf d S lam l v ∧
      |Hrat S lam l β u - Hrat S lam l β' u| ≤ 2 * (1 + lamc d) * thetaInf d S lam l v := by
  have hq : 0 < 1 - occMsg S lam u := by have := occMsg_lt_one hlam huS; linarith
  have hinv := inv_one_sub_occ_le hlam hhi huS
  have ho := theta_occ (d := d) (lam := lam) (l := l) hu
  have hp := theta_post (d := d) (lam := lam) hu hβ
  have hp' := theta_post (d := d) (lam := lam) hu hβ'
  have hθ : 0 ≤ thetaInf d S lam l v := le_trans (abs_nonneg _) ho
  constructor
  · have e : Hrat S lam l β u - 1 =
        (occMsg S lam u - postMsg S lam l β u) * (1 / (1 - occMsg S lam u)) := by
      unfold Hrat; field_simp; ring
    rw [e, abs_mul, abs_of_pos (one_div_pos.2 hq)]
    have : |occMsg S lam u - postMsg S lam l β u| ≤ 2 * thetaInf d S lam l v := by
      have := abs_sub_le (occMsg S lam u) ((d : ℝ)⁻¹) (postMsg S lam l β u)
      rw [abs_sub_comm ((d : ℝ)⁻¹)] at this; linarith
    calc |occMsg S lam u - postMsg S lam l β u| * (1 / (1 - occMsg S lam u))
        ≤ (2 * thetaInf d S lam l v) * (1 + lamc d) :=
          mul_le_mul this hinv (by positivity) (by positivity)
      _ = _ := by ring
  · have e : Hrat S lam l β u - Hrat S lam l β' u =
        (postMsg S lam l β' u - postMsg S lam l β u) * (1 / (1 - occMsg S lam u)) := by
      unfold Hrat; field_simp; ring
    rw [e, abs_mul, abs_of_pos (one_div_pos.2 hq)]
    have : |postMsg S lam l β' u - postMsg S lam l β u| ≤ 2 * thetaInf d S lam l v := by
      have := abs_sub_le (postMsg S lam l β' u) ((d : ℝ)⁻¹) (postMsg S lam l β u)
      rw [abs_sub_comm ((d : ℝ)⁻¹)] at this; linarith
    calc |postMsg S lam l β' u - postMsg S lam l β u| * (1 / (1 - occMsg S lam u))
        ≤ (2 * thetaInf d S lam l v) * (1 + lamc d) :=
          mul_le_mul this hinv (by positivity) (by positivity)
      _ = _ := by ring

end Theta

end CritFPTAS.SCHeat.H6R

namespace CritFPTAS.SCHeat.H6R

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

variable {α : Type u} [Fintype α] [DecidableEq α]

section Step

variable {d : ℕ} {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ}

/-- The real-number core of the partial Lipschitz bound of `G = F(H_v)/H_v`. -/
lemma lip_alg {Λ a b D D' p A x x' M N : ℝ} (hD : 0 < D) (hD' : 0 < D')
    (hdiff : D - D' = p * A * (x - x')) (hp0 : 0 ≤ p) (hA0 : 0 ≤ A)
    (hfd : |a - b| ≤ Λ * |1 / D - 1 / D'|) (hb : Λ * (1 / D') + |b| ≤ N) (hpA : p * A ≤ M)
    (hN : 0 ≤ N) : |a / (1 / D) - b / (1 / D')| ≤ N * M * |x - x'| := by
  rw [one_div, one_div, div_inv_eq_mul, div_inv_eq_mul]
  have h1D : |1 / D - 1 / D'| = |D - D'| / (D * D') := by
    rw [div_sub_div _ _ hD.ne' hD'.ne', abs_div, abs_of_pos (mul_pos hD hD'), one_mul, mul_one,
      abs_sub_comm]
  have hm : |a * D - b * D'| ≤ (Λ * (1 / D') + |b|) * |D - D'| := by
    rw [show a * D - b * D' = (a - b) * D + b * (D - D') by ring]
    calc |(a - b) * D + b * (D - D')| ≤ |(a - b) * D| + |b * (D - D')| := abs_add_le _ _
      _ = |a - b| * D + |b| * |D - D'| := by rw [abs_mul, abs_mul, abs_of_pos hD]
      _ ≤ Λ * (|D - D'| / (D * D')) * D + |b| * |D - D'| :=
          add_le_add_left (mul_le_mul_of_nonneg_right (h1D ▸ hfd) hD.le) _
      _ = (Λ * (1 / D') + |b|) * |D - D'| := by field_simp
  calc |a * D - b * D'| ≤ (Λ * (1 / D') + |b|) * |D - D'| := hm
    _ ≤ N * |D - D'| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    _ = N * (p * A * |x - x'|) := by
        rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg hp0 hA0)]
    _ ≤ N * (M * |x - x'|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpA (abs_nonneg _)) hN
    _ = N * M * |x - x'| := by ring

/-- The partial Lipschitz constants of `G = F(H_v)/H_v` in the child variables (C-3 §3, "Exact
(H6) transfer"): `p_v ∏_{k≠c} sup H_k · (sup H_v + diam H_v) · Λ`. -/
lemma G_lip (H3 : H3At α) (hlam : ∀ x ∈ S, 0 < lam x) {v : List α} (hv : v ∈ S)
    (hvl : v.length < l) {Λ θ c₁ : ℝ} (hΛ : 0 ≤ Λ) (hθ : 0 ≤ θ) (hc₁ : 0 ≤ c₁)
    (f : Finset (List α) → ℝ)
    (hf : ∀ β β', β ⊆ level (subtree S v) l → β' ⊆ level (subtree S v) l →
      |f β - f β'| ≤ Λ * |Hrat S lam l β v - Hrat S lam l β' v|)
    (hfb : ∀ β ⊆ level (subtree S v) l, |f β| ≤ Λ * (c₁ * θ))
    (hHv : ∀ β ⊆ level S l, Hrat S lam l β v ≤ 1 + c₁ * θ)
    (hHk : ∀ (k : α) (β : Finset (List α)), β ⊆ level S l →
      Hrat S lam l β (v ++ [k]) ≤ 1 + c₁ * θ)
    (hp : occMsg S lam v ≤ (d : ℝ)⁻¹ + θ) :
    ∀ (i : α) (β β' : Finset (List α)), β ⊆ level (sub0 S v) l → β' ⊆ level (sub0 S v) l →
      (∀ s : List α, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
      |f β / Hrat S lam l β v - f β' / Hrat S lam l β' v| ≤
        Λ * (((d : ℝ)⁻¹ + θ) * (1 + c₁ * θ) ^ Fintype.card α * (1 + 2 * c₁ * θ)) *
          |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])| := by
  intro i β β' hβ hβ' hag
  rw [level_sub0 hvl] at hβ hβ'
  have hβS : β ⊆ level S l := hβ.trans (level_mono (subtree_sub S v) l)
  have hβ'S : β' ⊆ level S l := hβ'.trans (level_mono (subtree_sub S v) l)
  have hl0 : ∀ x ∈ S, 0 ≤ lam x := fun x hx => (hlam x hx).le
  have hp0 : 0 ≤ occMsg S lam v := occMsg_nonneg hlam v
  have hA' : ∏ k ∈ univ.erase i, Hrat S lam l β' (v ++ [k]) =
      ∏ k ∈ univ.erase i, Hrat S lam l β (v ++ [k]) := by
    refine prod_congr rfl fun k hk => (Hrat_local fun s hs => ?_).symm
    exact hag s fun h => (ne_of_mem_erase hk) (pre_child_eq hs h)
  have hA0 : 0 ≤ ∏ k ∈ univ.erase i, Hrat S lam l β (v ++ [k]) :=
    prod_nonneg fun k _ => Hrat_nonneg hlam l β _
  have hAle : ∏ k ∈ univ.erase i, Hrat S lam l β (v ++ [k]) ≤
      (1 + c₁ * θ) ^ Fintype.card α := by
    calc ∏ k ∈ univ.erase i, Hrat S lam l β (v ++ [k]) ≤ ∏ _k ∈ univ.erase i, (1 + c₁ * θ) :=
          prod_le_prod₀ (fun k _ => Hrat_nonneg hlam l β _) fun k _ => hHk k β hβS
      _ = (1 + c₁ * θ) ^ (univ.erase i).card := prod_const _
      _ ≤ (1 + c₁ * θ) ^ Fintype.card α :=
          pow_le_pow_right₀ (by nlinarith) (by
            rw [card_erase_of_mem (mem_univ i), card_univ]; omega)
  have hX : ∏ k, Hrat S lam l β (v ++ [k]) =
      Hrat S lam l β (v ++ [i]) * ∏ k ∈ univ.erase i, Hrat S lam l β (v ++ [k]) :=
    (mul_prod_erase univ _ (mem_univ i)).symm
  have hX' : ∏ k, Hrat S lam l β' (v ++ [k]) =
      Hrat S lam l β' (v ++ [i]) * ∏ k ∈ univ.erase i, Hrat S lam l β (v ++ [k]) := by
    rw [← hA']; exact (mul_prod_erase univ _ (mem_univ i)).symm
  have hD := h3_den_pos (l := l) hlam β hv
  have hD' := h3_den_pos (l := l) hlam β' hv
  have hH := H3 S lam hl0 l β hβS v hv hvl
  have hH' := H3 S lam hl0 l β' hβ'S v hv hvl
  have hfd := hf β β' hβ hβ'
  rw [hH, hH'] at hfd
  have hb : Λ * (1 / (1 - occMsg S lam v + occMsg S lam v * ∏ k, Hrat S lam l β' (v ++ [k]))) +
      |f β'| ≤ Λ * (1 + 2 * c₁ * θ) := by
    have h1 := hHv β' hβ'S
    rw [hH'] at h1
    have h2 := hfb β' hβ'
    nlinarith
  rw [hH, hH']
  refine (lip_alg hD hD' ?_ hp0 hA0 hfd hb (mul_le_mul hp hAle hA0 (le_trans hp0 hp))
    (by positivity)).trans (le_of_eq (by ring))
  rw [hX, hX']; ring

lemma bnd_step (hd : 2 ≤ d) (hcard : Fintype.card α ≤ d + 1) {C K Λ c₁ θ : ℝ} (hC : 0 ≤ C)
    (hΛ : 0 ≤ Λ) (hc₁ : 0 ≤ c₁) (hθ : 0 ≤ θ) (hK : (d : ℝ) + c₁ * (d + 4) ≤ K)
    {v s : List α} (hvl : v.length < l) (hpre : v <+: s) (hθv : thetaInf d S lam l v = θ) :
    bnd d S lam l C K (Λ * (((d : ℝ)⁻¹ + θ) * (1 + c₁ * θ) ^ Fintype.card α *
        (1 + 2 * c₁ * θ))) (l - v.length - 1) (Ioo v.length l) s * (1 + c₁ * θ) ≤
      bnd d S lam l C K Λ (l - v.length) (Ico v.length l) s := by
  unfold bnd
  have hIco : ∑ t ∈ Ico v.length l, thetaInf d S lam l (s.take t) =
      thetaInf d S lam l (s.take v.length) + ∑ t ∈ Ioo v.length l, thetaInf d S lam l (s.take t) := by
    rw [← Ioo_insert_left hvl, sum_insert left_notMem_Ioo]
  have htake : s.take v.length = v := (List.prefix_iff_eq_take.1 hpre).symm
  rw [hIco, htake, hθv, show l - v.length = (l - v.length - 1) + 1 by omega, pow_succ]
  have hf := factor_le hd hcard hc₁ hθ
  have hK' : Real.exp (((d : ℝ) + c₁ * (d + 4)) * θ) ≤ Real.exp (K * θ) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hK hθ)
  have hδ : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  set E := Real.exp (K * ∑ t ∈ Ioo v.length l, thetaInf d S lam l (s.take t))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  calc C * (Λ * (((d : ℝ)⁻¹ + θ) * (1 + c₁ * θ) ^ Fintype.card α * (1 + 2 * c₁ * θ))) *
        ((d : ℝ)⁻¹) ^ (l - v.length - 1) * E * (1 + c₁ * θ)
      = (C * Λ * ((d : ℝ)⁻¹) ^ (l - v.length - 1) * E) *
          (((d : ℝ)⁻¹ + θ) * (1 + c₁ * θ) ^ Fintype.card α * (1 + 2 * c₁ * θ) *
            (1 + c₁ * θ)) := by ring
    _ ≤ (C * Λ * ((d : ℝ)⁻¹) ^ (l - v.length - 1) * E) * ((d : ℝ)⁻¹ * Real.exp (K * θ)) :=
        mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_left hK' hδ))
          (by positivity)
    _ = C * Λ * (((d : ℝ)⁻¹) ^ (l - v.length - 1) * (d : ℝ)⁻¹) *
          Real.exp (K * (θ + ∑ t ∈ Ioo v.length l, thetaInf d S lam l (s.take t))) := by
        rw [mul_add, Real.exp_add]; ring

/-- **Form (ii) from form (i)** at a free vertex strictly above the observation level. -/
lemma repII_of_repI (Hc : CfgSplitAt α) (H3 : H3At α) (H5 : H5At α)
    (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d)
    (hcard : Fintype.card α ≤ d + 1) (hd : 2 ≤ d) {C K : ℝ} (hC : 0 ≤ C)
    (hK : (d : ℝ) + 2 * (1 + lamc d) * (d + 4) ≤ K) {v : List α} (hv : v ∈ S)
    (hvl : v.length < l) (hI : RepI d S lam l C K v) : RepII d S lam l C K v := by
  intro Λ hΛ f hf hf0
  have hP : ∀ x ∈ subtree S v, 0 < lam x := fun x hx => hlam x (subtree_sub S v hx)
  obtain ⟨θ, hθe⟩ : ∃ θ, thetaInf d S lam l v = θ := ⟨_, rfl⟩
  set c₁ := 2 * (1 + lamc d) with hc₁def
  have hθ : 0 ≤ θ := hθe ▸ thetaInf_nonneg d S lam l v
  have hc₁ : 0 ≤ c₁ := by have := lamc_pos hd; positivity
  have hvk : v ∈ insert v (kids S v) := mem_insert_self _ _
  have hHv : ∀ β ⊆ level S l, Hrat S lam l β v ≤ 1 + c₁ * θ := fun β hβ => by
    have := (Hrat_theta hlam hhi hvk hv hβ hβ).1
    rw [hθe, abs_le] at this; linarith
  have hHk : ∀ (k : α) (β : Finset (List α)), β ⊆ level S l →
      Hrat S lam l β (v ++ [k]) ≤ 1 + c₁ * θ := fun k β hβ => by
    by_cases hk : v ++ [k] ∈ S
    · have := (Hrat_theta (v := v) hlam hhi (mem_insert_of_mem (mem_kids hk)) hk hβ hβ).1
      rw [hθe, abs_le] at this; linarith
    · rw [Hrat_notMem hβ hk]; nlinarith
  have hp : occMsg S lam v ≤ (d : ℝ)⁻¹ + θ := by
    have := theta_occ (d := d) (lam := lam) (l := l) hvk
    rw [hθe, abs_le] at this; linarith
  have hfb : ∀ β ⊆ level (subtree S v) l, |f β| ≤ Λ * (c₁ * θ) := by
    intro β hβ
    have hβS : β ⊆ level S l := hβ.trans (level_mono (subtree_sub S v) l)
    have e : f β = hcE (subtree S v) lam (fun J => f β - f (lev l J)) := by
      rw [hcE_sub, hcE_const' (φ := fun _ => f β) hP (f β) (fun _ => rfl), hf0, sub_zero]
    rw [e]
    refine abs_hcE_le hP fun I => ?_
    have hIS : lev l I.1 ⊆ level S l := (lev_cfg_le l I).trans (level_mono (subtree_sub S v) l)
    calc |f β - f (lev l I.1)| ≤ Λ * |Hrat S lam l β v - Hrat S lam l (lev l I.1) v| :=
          hf β _ hβ (lev_cfg_le l I)
      _ ≤ Λ * (c₁ * θ) := mul_le_mul_of_nonneg_left
          (hθe ▸ (Hrat_theta hlam hhi hvk hv hβS hIS).2) hΛ
  have hΛ' : 0 ≤ Λ * (((d : ℝ)⁻¹ + θ) * (1 + c₁ * θ) ^ Fintype.card α * (1 + 2 * c₁ * θ)) := by
    positivity
  have hG0 : hcE (sub0 S v) lam (fun J => f (lev l J) / Hrat S lam l (lev l J) v) = 0 := by
    rw [← density_inv Hc H3 hlam l hv hvl f]; exact hf0
  obtain ⟨a', ha1, ha2⟩ := hI _ hΛ' (fun β => f β / Hrat S lam l β v)
    (G_lip H3 hlam hv hvl hΛ hθ hc₁ f hf hfb hHv hHk hp) hG0
  refine ⟨fun s γ => a' s γ * Hrat S lam l (insert s γ) v,
    transfer Hc H3 H5 hlam hv hvl f a' ha1, fun β hβ s hs => ?_⟩
  rw [level_sub0 hvl] at ha2
  have h1 := ha2 β hβ s hs
  have hins : insert s (β.erase s) ⊆ level S l := by
    intro γ hγ
    rcases mem_insert.1 hγ with rfl | h
    · exact level_mono (subtree_sub S v) l hs
    · exact level_mono (subtree_sub S v) l (hβ (mem_of_mem_erase h))
  have h2 : |Hrat S lam l (insert s (β.erase s)) v| ≤ 1 + c₁ * θ := by
    rw [abs_of_nonneg (Hrat_nonneg hlam l _ v)]; exact hHv _ hins
  have hpre : v <+: s := (mem_subtree.1 (mem_level.1 hs).1).2
  calc |a' s (β.erase s) * Hrat S lam l (insert s (β.erase s)) v|
      = |a' s (β.erase s)| * |Hrat S lam l (insert s (β.erase s)) v| := abs_mul _ _
    _ ≤ bnd d S lam l C K (Λ * (((d : ℝ)⁻¹ + θ) * (1 + c₁ * θ) ^ Fintype.card α *
          (1 + 2 * c₁ * θ))) (l - v.length - 1) (Ioo v.length l) s * (1 + c₁ * θ) :=
        mul_le_mul h1 h2 (abs_nonneg _) (bnd_nonneg d S lam l hC hΛ' _ _ _)
    _ ≤ bnd d S lam l C K Λ (l - v.length) (Ico v.length l) s :=
        bnd_step hd hcard hC hΛ hc₁ hθ (by rw [hc₁def]; linarith) hvl hpre hθe

/-- **The leaf case** `h = 0`: `F(H_v) = (F(0) − F(1/q_v)) Y_v`. -/
lemma repII_base (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d) {C K : ℝ}
    (hC : 1 + lamc d ≤ C) {v : List α} (hv : v ∈ S) (hvl : v.length = l) :
    RepII d S lam l C K v := by
  intro Λ hΛ f hf hf0
  have hP : ∀ x ∈ subtree S v, 0 < lam x := fun x hx => hlam x (subtree_sub S v hx)
  have hvP : v ∈ subtree S v := mem_subtree.2 ⟨hv, List.prefix_refl v⟩
  have hLv : level (subtree S v) l = {v} := by
    ext γ; simp only [mem_level, mem_singleton, mem_subtree]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact (h1.eq_of_length (by rw [h2, hvl])).symm
    · rintro rfl; exact ⟨⟨hv, List.prefix_refl _⟩, hvl⟩
  have hlevI : ∀ I : Cfg (subtree S v), lev l I.1 = if v ∈ I.1 then {v} else ∅ := by
    intro I
    ext γ
    simp only [lev, mem_filter]
    split_ifs with hm
    · rw [mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact ((mem_subtree.1 (cfg_sub I h1)).2.eq_of_length (by rw [h2, hvl])).symm
      · rintro rfl; exact ⟨hm, hvl⟩
    · simp only [notMem_empty, iff_false, not_and]
      intro h1 h2
      have := ((mem_subtree.1 (cfg_sub I h1)).2.eq_of_length (by rw [h2, hvl])).symm
      exact hm (this ▸ h1)
  have hq : 0 < 1 - occMsg S lam v := by have := occMsg_lt_one hlam hv; linarith
  -- the mean of `f`
  have hE : hcE (subtree S v) lam (fun J => f (lev l J)) = f ∅ + (f {v} - f ∅) * occMsg S lam v := by
    rw [hcE_congr' (ψ := fun J => f ∅ + (f {v} - f ∅) * ind v J) (fun I => by
        rw [hlevI I]; unfold ind; split_ifs <;> ring), hcE_add,
      hcE_const' (φ := fun _ => f ∅) hP (f ∅) (fun _ => rfl), hcE_mul_left]
    rfl
  -- the conditional innovation
  have hY : ∀ β ⊆ level (subtree S v) l,
      condLev (subtree S v) lam l (Ysh (subtree S v) lam v) β = ind v β - occMsg S lam v := by
    intro β hβ
    have hocc : occMsg (subtree S v) lam v = occMsg S lam v :=
      occMsg_eq_of_subtree (subtree_subtree S (List.prefix_refl v))
    rw [condLev_congr (Y' := fun J => (fun β => ind v β - occMsg S lam v) (lev l J)) (fun I => by
      simp only
      unfold Ysh
      rw [hocc, ← ind_lev hvl]
      have : parInd v I.1 = 0 := by
        unfold parInd
        rw [if_neg]
        rintro ⟨hne, hmem⟩
        have h1 := (mem_subtree.1 (cfg_sub I hmem)).2.length_le
        have h2 := List.length_pos_iff.2 hne
        rw [List.length_dropLast] at h1
        omega
      rw [this]; ring)]
    exact condLev_lev hP (fun β => ind v β - occMsg S lam v) hβ
  refine ⟨fun _ _ => f {v} - f ∅, fun β hβ => ?_, fun β hβ s hs => ?_⟩
  · rw [hLv, sum_singleton, hY β hβ]
    rw [hE] at hf0
    rw [hLv] at hβ
    rcases subset_singleton_iff.1 hβ with rfl | rfl
    · simp only [ind, notMem_empty, if_false]; linarith
    · simp only [ind, mem_singleton_self, if_true]; linarith
  · have hsub1 : ({v} : Finset (List α)) ⊆ level (subtree S v) l := by rw [hLv]
    have hsub0 : (∅ : Finset (List α)) ⊆ level (subtree S v) l := empty_subset _
    have h1 := hf {v} ∅ hsub1 hsub0
    have hH1 : Hrat S lam l {v} v = 0 := by
      unfold Hrat postMsg; rw [if_pos hvl]; simp [ind]
    have hH0 : Hrat S lam l ∅ v = 1 / (1 - occMsg S lam v) := by
      unfold Hrat postMsg; rw [if_pos hvl]; simp [ind]
    rw [hH1, hH0, zero_sub, abs_neg, abs_of_pos (one_div_pos.2 hq)] at h1
    have hinv := inv_one_sub_occ_le hlam hhi hv
    unfold bnd
    rw [show l - v.length = 0 by omega, show Ico v.length l = ∅ by rw [hvl]; exact Ico_self l,
      sum_empty, mul_zero, Real.exp_zero, pow_zero, mul_one, mul_one]
    calc |f {v} - f ∅| ≤ Λ * (1 / (1 - occMsg S lam v)) := h1
      _ ≤ Λ * (1 + lamc d) := mul_le_mul_of_nonneg_left hinv hΛ
      _ ≤ C * Λ := by nlinarith

/-- At a deleted vertex form (ii) is trivial (`H_v ≡ 1`, so a centred test vanishes). -/
lemma repII_notMem (hlam : ∀ x ∈ S, 0 < lam x) {C K : ℝ} (hC : 0 ≤ C) {v : List α}
    (hv : v ∉ S) : RepII d S lam l C K v := by
  intro Λ hΛ f hf hf0
  have hP : ∀ x ∈ subtree S v, 0 < lam x := fun x hx => hlam x (subtree_sub S v hx)
  have hz : ∀ β ⊆ level (subtree S v) l, f β = 0 := by
    intro β hβ
    rw [← hf0]
    refine (hcE_const' hP (f β) fun I => ?_).symm
    have h := hf (lev l I.1) β (lev_cfg_le l I) hβ
    rw [Hrat_notMem ((lev_cfg_le l I).trans (level_mono (subtree_sub S v) l)) hv,
      Hrat_notMem (hβ.trans (level_mono (subtree_sub S v) l)) hv, sub_self, abs_zero,
      mul_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  refine ⟨fun _ _ => 0, fun β hβ => ?_, fun β _ s _ => ?_⟩
  · rw [hz β hβ]; simp
  · rw [abs_zero]; exact bnd_nonneg d S lam l hC hΛ _ _ _

/-- **The joint induction** on the height `h = l − |v|`. -/
lemma repII_all (Hc : CfgSplitAt α) (H3 : H3At α) (H5 : H5At α)
    (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d)
    (hcard : Fintype.card α ≤ d + 1) (hd : 2 ≤ d) {C K : ℝ} (hC : 1 + lamc d ≤ C)
    (hK : (d : ℝ) + 2 * (1 + lamc d) * (d + 4) ≤ K) :
    ∀ (h : ℕ) (v : List α), v.length ≤ l → l - v.length = h → RepII d S lam l C K v := by
  have hC0 : 0 ≤ C := le_trans (by have := lamc_pos hd; linarith) hC
  intro h
  induction h with
  | zero =>
    intro v hvl hh
    by_cases hv : v ∈ S
    · exact repII_base hlam hhi hC hv (by omega)
    · exact repII_notMem hlam hC0 hv
  | succ h ih =>
    intro v hvl hh
    by_cases hv : v ∈ S
    · refine repII_of_repI Hc H3 H5 hlam hhi hcard hd hC0 hK hv (by omega) ?_
      exact repI_of Hc hlam hC0 v fun i => ih (v ++ [i]) (by simp; omega) (by simp; omega)
    · exact repII_notMem hlam hC0 hv

end Step

end CritFPTAS.SCHeat.H6R

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson CritFPTAS.SCHeat.H6R

theorem h6_rep_proof
    (H_cfg_split : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    (H_h3 : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ)
      (hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ) (β : Finset (List α)) (hβ : β ⊆ level S l)
      (v : List α) (hv : v ∈ S) (hvl : v.length < l),
      Hrat S lam l β v =
        1 / (1 - occMsg S lam v + occMsg S lam v * ∏ i, Hrat S lam l β (v ++ [i])))
    (H_h5_ident : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v) (l : ℕ) (s : List α)
      (hs : s ∈ level S l) (A g : Finset (List α) → ℝ),
      hcE S lam (fun J => A ((lev l J).erase s) * Ysh S lam s J * g (lev l J)) =
        (1 - occMsg S lam s) * hcE S lam (fun J => ind s J * A ((lev l J).erase s) *
          (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s))))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (v : List α), v ∈ S →
        v.length ≤ l → ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ F : ℝ → ℝ, (∀ x y, |F x - F y| ≤ Λ * |x - y|) →
          hcE (subtree S v) lam (fun J => F (Hrat S lam l (lev l J) v)) = 0 →
          ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level (subtree S v) l, F (Hrat S lam l β v) =
              ∑ s ∈ level (subtree S v) l, a s (β.erase s) *
                condLev (subtree S v) lam l (Ysh (subtree S v) lam s) β) ∧
            (∀ β ⊆ level (subtree S v) l, ∀ s ∈ level (subtree S v) l,
              |a s (β.erase s)| ≤ C * Λ * ((d : ℝ)⁻¹) ^ (l - v.length) *
                Real.exp (K * ∑ t ∈ Ico v.length l, thetaInf d S lam l (s.take t)))) ∧
        (v.length < l → ∀ G : Finset (List α) → ℝ,
          (∀ (i : α) (β β' : Finset (List α)), β ⊆ level ((subtree S v).erase v) l →
            β' ⊆ level ((subtree S v).erase v) l →
            (∀ s : List α, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
            |G β - G β'| ≤ Λ * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|) →
          hcE ((subtree S v).erase v) lam (fun J => G (lev l J)) = 0 →
          ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level ((subtree S v).erase v) l, G β =
              ∑ s ∈ level ((subtree S v).erase v) l, a s (β.erase s) *
                condLev ((subtree S v).erase v) lam l (Ysh ((subtree S v).erase v) lam s) β) ∧
            (∀ β ⊆ level ((subtree S v).erase v) l, ∀ s ∈ level ((subtree S v).erase v) l,
              |a s (β.erase s)| ≤ C * Λ * ((d : ℝ)⁻¹) ^ (l - v.length) *
                Real.exp (K * ∑ t ∈ Ioo v.length l, thetaInf d S lam l (s.take t)))) := by
  have hlc := lamc_pos hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  refine ⟨d * (1 + lamc d), d + 2 * (1 + lamc d) * (d + 4), by positivity, by positivity, ?_⟩
  intro α _ _ S lam hHT l v hv hvl Λ hΛ
  have Hc : CfgSplitAt α := fun S lam v F => H_cfg_split S lam v F
  have H3 : H3At α := fun S lam hlam l β hβ v hv hvl => H_h3 S lam hlam l β hβ v hv hvl
  have H5 : H5At α := fun S lam hlam l s hs A g => H_h5_ident S lam hlam l s hs A g
  have hlam : ∀ x ∈ S, 0 < lam x := fun x hx => lt_of_lt_of_le hlo (hHT.lam_lo x hx)
  have hall := repII_all (d := d) (l := l) Hc H3 H5 hlam hHT.lam_hi hHT.card_le hd
    (C := 1 + lamc d) (K := d + 2 * (1 + lamc d) * (d + 4)) le_rfl le_rfl
  constructor
  · intro F hF hF0
    obtain ⟨a, ha1, ha2⟩ := hall (l - v.length) v hvl rfl Λ hΛ
      (fun β => F (Hrat S lam l β v)) (fun β β' _ _ => hF _ _) hF0
    refine ⟨a, ha1, fun β hβ s hs => (ha2 β hβ s hs).trans ?_⟩
    unfold bnd
    have hX : 0 ≤ (1 + lamc d) * Λ * ((d : ℝ)⁻¹) ^ (l - v.length) *
        Real.exp ((d + 2 * (1 + lamc d) * (d + 4)) *
          ∑ t ∈ Ico v.length l, thetaInf d S lam l (s.take t)) := by positivity
    calc (1 + lamc d) * Λ * ((d : ℝ)⁻¹) ^ (l - v.length) *
          Real.exp ((d + 2 * (1 + lamc d) * (d + 4)) *
            ∑ t ∈ Ico v.length l, thetaInf d S lam l (s.take t))
        = 1 * ((1 + lamc d) * Λ * ((d : ℝ)⁻¹) ^ (l - v.length) *
          Real.exp ((d + 2 * (1 + lamc d) * (d + 4)) *
            ∑ t ∈ Ico v.length l, thetaInf d S lam l (s.take t))) := (one_mul _).symm
      _ ≤ d * ((1 + lamc d) * Λ * ((d : ℝ)⁻¹) ^ (l - v.length) *
          Real.exp ((d + 2 * (1 + lamc d) * (d + 4)) *
            ∑ t ∈ Ico v.length l, thetaInf d S lam l (s.take t))) :=
          mul_le_mul_of_nonneg_right hd1 hX
      _ = _ := by ring
  · intro hvl' G hG hG0
    obtain ⟨a, ha1, ha2⟩ := repI_of Hc hlam (by positivity) v
      (fun i => hall (l - (v ++ [i]).length) (v ++ [i]) (by simp; omega) rfl) Λ hΛ G hG hG0
    refine ⟨a, ha1, fun β hβ s hs => (ha2 β hβ s hs).trans (le_of_eq ?_)⟩
    unfold bnd
    rw [show l - v.length = (l - v.length - 1) + 1 by omega, pow_succ]
    have hdd : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd0
    calc (1 + lamc d) * Λ * ((d : ℝ)⁻¹) ^ (l - v.length - 1) *
          Real.exp ((d + 2 * (1 + lamc d) * (d + 4)) *
            ∑ t ∈ Ioo v.length l, thetaInf d S lam l (s.take t))
        = (1 + lamc d) * Λ * ((d : ℝ)⁻¹) ^ (l - v.length - 1) *
          Real.exp ((d + 2 * (1 + lamc d) * (d + 4)) *
            ∑ t ∈ Ioo v.length l, thetaInf d S lam l (s.take t)) * ((d : ℝ) * (d : ℝ)⁻¹) := by
          rw [hdd, mul_one]
      _ = _ := by ring

/-- The workflow-standard alias (§11.2 naming) of `h6_rep_proof`. -/
alias N.h6_rep := h6_rep_proof

end CritFPTAS.SCHeat

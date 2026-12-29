import CritFPTAS.SCHeatDefs
import CriticalCounting.Walks.Prop31.Join.ConvTanh
import CriticalCounting.HardCore.Forecast.WarmMoment
import CriticalCounting.Walks.HardCore.CheckAux
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import CritFPTAS.SCHeatDefs2

/-!
# SC-HEAT, the proved building blocks of `h2u` (sorry-free library; round 1, split out in round 2)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §12.h2u (the round-1
prover's account of every lemma) and §14 (round-2 plan). This module is **verbatim** the
sorry-free part of the round-1 node file `SCHeatN_h2u.lean` (lines 76–1507 of the round-1 version,
sha256 `850864f4…3318`): every declaration keeps its name, statement and proof. It was split out so
that the round-2 provers of `h2u_unroll` and `h2u` can import the 31 building blocks (a file whose
main theorem is `sorry` may not be imported, LOCAL_WORKFLOW §4c). The only addition is the bridge
`h2u_secW_eq_secWt` (by `rfl`) to the frozen definition `secWt` of `SCHeatDefs2`, and
`h2u_line_eq_secLine`.

Contents (see the round-1 docstring, now in §12.h2u of the design log):
* Part A, representation algebra (heat (H5)): `h2u_lm`, `h2u_ln`, `h2u_lm_pos`,
  `h2u_condLev_sub_const`, `h2u_ln_Ysh`, `h2u_rep_iff`, `h2u_transfer`.
* Part A′, the Markov property at the level: `h2u_level_markov`, `h2u_condLev_upper`,
  `h2u_condLev_root`, `h2u_lhs_eq`.
* Part A″, the (H3) density and the transfer to the parent: `h2u_postMsg_eq_condLev`,
  `h2u_ln_vacant`, `h2u_marg_lt_one`, `h2u_density`, `h2u_level_erase`, `h2u_occMsg_erase`,
  `h2u_transfer_parent` (hypothesis: the frozen `h5_ident`).
* Part A‴, centring and the root representation: `h2u_sum_lev`, `h2u_sum_vacant`, `h2u_EH`,
  `h2u_root_rep` (hypothesis: the frozen `h6_rep`).
* Part B, angle analysis: `h2u_hasDerivAt_angA_line`, `h2u_line`, `h2u_secW`, `h2u_angA_secant`,
  `h2u_rpow_integral_le`, `h2u_secW_rpow_sum_le`, `h2u_secW_c5`, `h2u_parOcc_lip`,
  `h2u_secW_le_exp`, `h2u_ddT`, `h2u_ddT_spec`, `h2u_H7_identity`, `h2u_logH_hasDerivAt`,
  `h2u_logH_lip`.
* Part C: `h2u_level_zero`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

universe u

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-! ### Part A. Level masses and the representation algebra of heat (H5) -/

section Rep

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- The (unnormalized) level mass `Σ_{I : B_l(I) = β} wt(I)`: the denominator of `condLev`. -/
def h2u_lm (T : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α)) : ℝ :=
  ∑ I : Cfg T, if lev l I.1 = β then wt T lam I else 0

/-- The numerator of `condLev`. -/
def h2u_ln (T : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (f : Finset (List α) → ℝ)
    (β : Finset (List α)) : ℝ :=
  ∑ I : Cfg T, if lev l I.1 = β then wt T lam I * f I.1 else 0

lemma h2u_condLev_eq (T : Finset (List α)) (lam : List α → ℝ) (l : ℕ)
    (f : Finset (List α) → ℝ) (β : Finset (List α)) :
    condLev T lam l f β = h2u_ln T lam l f β / h2u_lm T lam l β := rfl

lemma h2u_wt_pos {T : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ T, 0 < lam v)
    (I : Cfg T) : 0 < wt T lam I :=
  hcWt_pos (treeG α) hlam I

lemma h2u_lm_nonneg {T : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ T, 0 < lam v)
    (l : ℕ) (β : Finset (List α)) : 0 ≤ h2u_lm T lam l β :=
  sum_nonneg fun I _ => by
    split_ifs
    · exact (h2u_wt_pos hlam I).le
    · exact le_rfl

/-- Sites of one level are pairwise non-adjacent, so a subset of a level is a configuration. -/
lemma h2u_level_indep {T : Finset (List α)} {l : ℕ} {β : Finset (List α)}
    (hβ : β ⊆ level T l) : β ∈ indepSets (treeG α) T := by
  rw [mem_indepSets_iff]
  refine ⟨fun x hx => (mem_filter.1 (hβ hx)).1, fun x hx y hy hxy => ?_⟩
  have hxl := (mem_filter.1 (hβ hx)).2
  have hyl := (mem_filter.1 (hβ hy)).2
  rcases hxy with ⟨i, h⟩ | ⟨i, h⟩
  · have := congrArg List.length h; simp at this; omega
  · have := congrArg List.length h; simp at this; omega

/-- The level masses of the level subsets are positive (heat §1: "Every assignment of the
remaining available observed sites permits that value"). -/
lemma h2u_lm_pos {T : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ T, 0 < lam v)
    {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level T l) : 0 < h2u_lm T lam l β := by
  have hmem := h2u_level_indep hβ
  have hlev : lev l β = β := by
    unfold lev
    exact filter_true_of_mem fun x hx => (mem_filter.1 (hβ hx)).2
  refine sum_pos' (fun I _ => ?_) ⟨⟨β, hmem⟩, mem_univ _, ?_⟩
  · split_ifs
    · exact (h2u_wt_pos hlam I).le
    · exact le_rfl
  · simp only [hlev, if_true]
    exact h2u_wt_pos hlam _

lemma h2u_hcZ_pos {T : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ T, 0 < lam v) :
    0 < hcZ T lam := by
  have h0 : (∅ : Finset (List α)) ∈ indepSets (treeG α) T := by
    rw [mem_indepSets_iff]; exact ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
  exact sum_pos (fun I _ => h2u_wt_pos hlam I) ⟨⟨∅, h0⟩, mem_univ _⟩

/-- `condLev` commutes with subtracting a constant on the level subsets. -/
lemma h2u_condLev_sub_const {T : Finset (List α)} {lam : List α → ℝ}
    (hlam : ∀ v ∈ T, 0 < lam v) {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level T l)
    (f : Finset (List α) → ℝ) (c : ℝ) :
    condLev T lam l (fun J => f J - c) β = condLev T lam l f β - c := by
  have hm := (h2u_lm_pos hlam hβ).ne'
  rw [h2u_condLev_eq, h2u_condLev_eq, eq_sub_iff_add_eq, div_add' _ _ _ hm, div_left_inj' hm]
  unfold h2u_ln h2u_lm
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  split_ifs <;> ring

/-- **Mass form of `E[Y_s | B_l]`** (heat (H5): "`E[a_sY_sg]=q_sE[σ_sa_sΔ_sg]` … This follows by
conditioning off the leaf in the tree truncated at that level"), from the `h5_ident` instance
at `s` (hypothesis `h5`, i.e. `H_h5_ident T lam hlam l s hs`) with `A ≡ 1` and `g = 1{· = β}`:
the numerator of `condLev T lam l (Ysh T lam s) β` is `q_s · m(β)` if `s ∈ β` and `−q_s m(β ∪ s)`
otherwise. -/
lemma h2u_ln_Ysh {T : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ T, 0 < lam v)
    {l : ℕ} {s : List α} (hs : s ∈ level T l)
    (h5 : ∀ (A g : Finset (List α) → ℝ),
      hcE T lam (fun J => A ((lev l J).erase s) * Ysh T lam s J * g (lev l J)) =
        (1 - occMsg T lam s) * hcE T lam (fun J => ind s J * A ((lev l J).erase s) *
          (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s))))
    (β : Finset (List α)) :
    h2u_ln T lam l (Ysh T lam s) β = (1 - occMsg T lam s) *
      (if s ∈ β then h2u_lm T lam l β else -h2u_lm T lam l (insert s β)) := by
  have hsl : s.length = l := (mem_filter.1 hs).2
  have hZ := (h2u_hcZ_pos hlam).ne'
  have e := h5 (fun _ => 1) (fun γ => if γ = β then 1 else 0)
  unfold hcE at e
  rw [div_eq_iff hZ, mul_assoc, div_mul_cancel₀ _ hZ] at e
  -- left side
  have eL : ∑ I : Cfg T, wt T lam I * (1 * Ysh T lam s I.1 *
      (if lev l I.1 = β then (1 : ℝ) else 0)) = h2u_ln T lam l (Ysh T lam s) β := by
    unfold h2u_ln
    refine sum_congr rfl fun I _ => ?_
    split_ifs <;> ring
  -- right side
  have eR : ∑ I : Cfg T, wt T lam I * (ind s I.1 * 1 *
      ((if insert s ((lev l I.1).erase s) = β then (1 : ℝ) else 0) -
        (if (lev l I.1).erase s = β then 1 else 0))) =
      (if s ∈ β then h2u_lm T lam l β else -h2u_lm T lam l (insert s β)) := by
    unfold h2u_lm
    by_cases hsβ : s ∈ β
    · rw [if_pos hsβ]
      refine sum_congr rfl fun I _ => ?_
      by_cases hsI : s ∈ I.1
      · have hsL : s ∈ lev l I.1 := mem_filter.2 ⟨hsI, hsl⟩
        rw [insert_erase hsL]
        have hne : (lev l I.1).erase s ≠ β := fun h => by
          rw [← h] at hsβ; exact (notMem_erase s _) hsβ
        simp only [ind, if_pos hsI, if_neg hne]
        split_ifs <;> ring
      · have hne : lev l I.1 ≠ β := fun h => by
          rw [← h] at hsβ; exact hsI (mem_filter.1 hsβ).1
        simp only [ind, if_neg hsI, if_neg hne]
        ring
    · rw [if_neg hsβ, ← sum_neg_distrib]
      refine sum_congr rfl fun I _ => ?_
      by_cases hsI : s ∈ I.1
      · have hsL : s ∈ lev l I.1 := mem_filter.2 ⟨hsI, hsl⟩
        rw [insert_erase hsL]
        have hne : lev l I.1 ≠ β := fun h => by rw [h] at hsL; exact hsβ hsL
        have hiff : (lev l I.1).erase s = β ↔ lev l I.1 = insert s β := by
          constructor
          · intro h; rw [← h, insert_erase hsL]
          · intro h; rw [h, erase_insert hsβ]
        simp only [ind, if_pos hsI, if_neg hne]
        by_cases h2 : lev l I.1 = insert s β
        · rw [if_pos (hiff.2 h2), if_pos h2]; ring
        · rw [if_neg (fun h => h2 (hiff.1 h)), if_neg h2]; ring
      · have hne : lev l I.1 ≠ insert s β := fun h => by
          have : s ∈ lev l I.1 := by rw [h]; exact mem_insert_self _ _
          exact hsI (mem_filter.1 this).1
        simp only [ind, if_neg hsI, if_neg hne]
        ring
  rw [eL, eR] at e
  exact e

/-- **A representation by the level innovations is a mass identity.** For `β ⊆ Λ_l`,
`f(β) = Σ_s a_s(β∖s) E[Y_s|B_l=β]` iff `f(β)m(β) = Σ_s a_s(β∖s) q_s (1{s∈β}m(β) − 1{s∉β}m(β∪s))`. -/
lemma h2u_rep_iff {T : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ T, 0 < lam v)
    {l : ℕ}
    (h5 : ∀ s ∈ level T l, ∀ (A g : Finset (List α) → ℝ),
      hcE T lam (fun J => A ((lev l J).erase s) * Ysh T lam s J * g (lev l J)) =
        (1 - occMsg T lam s) * hcE T lam (fun J => ind s J * A ((lev l J).erase s) *
          (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s))))
    (f : Finset (List α) → ℝ) (a : List α → Finset (List α) → ℝ) {β : Finset (List α)}
    (hβ : β ⊆ level T l) :
    (f β = ∑ s ∈ level T l, a s (β.erase s) * condLev T lam l (Ysh T lam s) β) ↔
      f β * h2u_lm T lam l β = ∑ s ∈ level T l, a s (β.erase s) * (1 - occMsg T lam s) *
        (if s ∈ β then h2u_lm T lam l β else -h2u_lm T lam l (insert s β)) := by
  have hm := (h2u_lm_pos hlam hβ).ne'
  have e : ∑ s ∈ level T l, a s (β.erase s) * condLev T lam l (Ysh T lam s) β =
      (∑ s ∈ level T l, a s (β.erase s) * (1 - occMsg T lam s) *
        (if s ∈ β then h2u_lm T lam l β else -h2u_lm T lam l (insert s β))) /
          h2u_lm T lam l β := by
    rw [sum_div]
    refine sum_congr rfl fun s hs => ?_
    rw [h2u_condLev_eq, h2u_ln_Ysh hlam hs (h5 s hs)]
    ring
  rw [e, eq_div_iff hm]

/-- **The (H5) transfer between two Gibbs laws** (heat §1: "A representation by the `Y_s`'s in that
child transfers to the parent by multiplying the coefficient at `s` by `H_v^{(s)}=H_v|_{σ_s=1}`";
"The likelihood factor of (H3) at spin one is canceled by (H5), which omits that spin"). Let `T₁`
(e.g. the product law of the children, `(subtree S v).erase v`) and `T₂` (e.g. the descendant law
`subtree S v`) have the same level-`l` sites and the same messages there, and level masses related
by the density `1/H`: `m₂(β) H(β) = κ m₁(β)`. If `G` has a `T₁`-representation with coefficients
`a`, then `G·H` has a `T₂`-representation with coefficients `a_s(γ) · H(γ ∪ {s})` (still omitting
`σ_s`). -/
lemma h2u_transfer {T₁ T₂ : Finset (List α)} {lam : List α → ℝ}
    (hlam₁ : ∀ v ∈ T₁, 0 < lam v) (hlam₂ : ∀ v ∈ T₂, 0 < lam v) {l : ℕ}
    (hlev : level T₁ l = level T₂ l)
    (h5₁ : ∀ s ∈ level T₁ l, ∀ (A g : Finset (List α) → ℝ),
      hcE T₁ lam (fun J => A ((lev l J).erase s) * Ysh T₁ lam s J * g (lev l J)) =
        (1 - occMsg T₁ lam s) * hcE T₁ lam (fun J => ind s J * A ((lev l J).erase s) *
          (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s))))
    (h5₂ : ∀ s ∈ level T₂ l, ∀ (A g : Finset (List α) → ℝ),
      hcE T₂ lam (fun J => A ((lev l J).erase s) * Ysh T₂ lam s J * g (lev l J)) =
        (1 - occMsg T₂ lam s) * hcE T₂ lam (fun J => ind s J * A ((lev l J).erase s) *
          (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s))))
    (hq : ∀ s ∈ level T₁ l, occMsg T₁ lam s = occMsg T₂ lam s)
    (H : Finset (List α) → ℝ) {κ : ℝ} (hκ : κ ≠ 0)
    (hdens : ∀ β ⊆ level T₁ l, h2u_lm T₂ lam l β * H β = κ * h2u_lm T₁ lam l β)
    (G : Finset (List α) → ℝ) (a : List α → Finset (List α) → ℝ)
    (hrep : ∀ β ⊆ level T₁ l,
      G β = ∑ s ∈ level T₁ l, a s (β.erase s) * condLev T₁ lam l (Ysh T₁ lam s) β) :
    ∀ β ⊆ level T₂ l, G β * H β = ∑ s ∈ level T₂ l,
      (a s (β.erase s) * H (insert s (β.erase s))) * condLev T₂ lam l (Ysh T₂ lam s) β := by
  intro β hβ
  have hβ₁ : β ⊆ level T₁ l := hlev ▸ hβ
  refine (h2u_rep_iff hlam₂ h5₂ (fun γ => G γ * H γ) (fun s γ => a s γ * H (insert s γ)) hβ).2 ?_
  have h1 := (h2u_rep_iff hlam₁ h5₁ G a hβ₁).1 (hrep β hβ₁)
  have hm1 : ∀ γ ⊆ level T₁ l, h2u_lm T₁ lam l γ = h2u_lm T₂ lam l γ * H γ / κ := fun γ hγ => by
    rw [hdens γ hγ]; field_simp
  calc G β * H β * h2u_lm T₂ lam l β = (G β * h2u_lm T₁ lam l β) * κ := by
        rw [hm1 β hβ₁]; field_simp
    _ = _ := by
      rw [h1, sum_mul, ← hlev]
      refine sum_congr rfl fun s hs => ?_
      have hsβ1 : insert s β ⊆ level T₁ l := insert_subset hs hβ₁
      rw [hq s hs]
      by_cases hsβ : s ∈ β
      · rw [if_pos hsβ, if_pos hsβ, hm1 β hβ₁, insert_erase hsβ]
        field_simp
      · rw [if_neg hsβ, if_neg hsβ, hm1 _ hsβ1, erase_eq_of_notMem hsβ]
        field_simp

end Rep

/-! ### Part A′. The Markov property at the observation level -/

section Markov

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- The sites strictly below the observation level `l` that remain free given the level data `β`
(the children of occupied level sites are deleted). -/
def h2u_below (T : Finset (List α)) (l : ℕ) (β : Finset (List α)) : Finset (List α) :=
  (T.filter (fun γ => l < γ.length)).filter (fun γ => ∀ s ∈ β, γ.dropLast ≠ s)

lemma h2u_adj_len {x y : List α} (h : (treeG α).Adj x y) :
    y.length = x.length + 1 ∨ x.length = y.length + 1 := by
  rcases (h : treeAdj x y) with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · left; simp
  · right; simp

lemma h2u_adj_up {x y : List α} (h : (treeG α).Adj x y) (hl : y.length = x.length + 1) :
    y.dropLast = x := by
  rcases (h : treeAdj x y) with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp
  · simp at hl; omega

lemma h2u_adj_parent {v : List α} (hv : v ≠ []) : (treeG α).Adj v.dropLast v :=
  Or.inl ⟨v.getLast hv, (List.dropLast_concat_getLast hv).symm⟩

/-- **The Markov property at a level** (heat (H9): "By the Markov property"; (H2): the posterior
`p*` is "the posterior probability with predecessor vacant given the observed descendants").
Summing over the configurations with level data `β`, a test of the part above the level factors
through the Gibbs law of `truncPin T l β` (the tree above the level with the parents of occupied
level sites deleted); the level weight `∏_β λ` and the partition function of the part below the
level are common factors. -/
theorem h2u_level_markov (T : Finset (List α)) (lam : List α → ℝ) {l : ℕ}
    {β : Finset (List α)} (hβ : β ⊆ level T l) (f : Finset (List α) → ℝ) :
    ∑ I : Cfg T, (if lev l I.1 = β then wt T lam I * f (I.1.filter (fun γ => γ.length < l))
      else 0) =
      (∏ s ∈ β, lam s) * hcZ (h2u_below T l β) lam *
        ∑ U : Cfg (truncPin T l β), wt (truncPin T l β) lam U * f U.1 := by
  have hβT : β ⊆ T := fun x hx => (mem_filter.1 (hβ hx)).1
  have hβl : ∀ s ∈ β, s.length = l := fun x hx => (mem_filter.1 (hβ hx)).2
  set U := truncPin T l β with hU
  set W := h2u_below T l β with hW
  -- left side over the filtered finset of independent sets
  have hL : ∑ I : Cfg T, (if lev l I.1 = β then wt T lam I * f (I.1.filter
      (fun γ => γ.length < l)) else 0) =
      ∑ I ∈ (indepSets (treeG α) T).filter (fun I => lev l I = β),
        (∏ x ∈ I, lam x) * f (I.filter (fun γ => γ.length < l)) := by
    rw [sum_filter]
    exact sum_coe_sort (indepSets (treeG α) T)
      (fun I => if lev l I = β then (∏ x ∈ I, lam x) * f (I.filter (fun γ => γ.length < l))
        else 0)
  -- right side over the product finset
  have hR : (∏ s ∈ β, lam s) * hcZ W lam * ∑ A : Cfg U, wt U lam A * f A.1 =
      ∑ p ∈ (indepSets (treeG α) U) ×ˢ (indepSets (treeG α) W),
        (∏ s ∈ β, lam s) * ((∏ x ∈ p.2, lam x) * ((∏ x ∈ p.1, lam x) * f p.1)) := by
    have e1 : hcZ W lam = ∑ B ∈ indepSets (treeG α) W, ∏ x ∈ B, lam x :=
      sum_coe_sort (indepSets (treeG α) W) (fun B => ∏ x ∈ B, lam x)
    have e2 : ∑ A : Cfg U, wt U lam A * f A.1 =
        ∑ A ∈ indepSets (treeG α) U, (∏ x ∈ A, lam x) * f A :=
      sum_coe_sort (indepSets (treeG α) U) (fun A => (∏ x ∈ A, lam x) * f A)
    rw [e1, e2, sum_product, mul_sum]
    refine sum_congr rfl fun A _ => ?_
    dsimp only
    rw [mul_assoc, sum_mul, mul_sum]
  rw [hL, hR]
  refine sum_nbij' (fun I => (I.filter (fun γ => γ.length < l), I.filter (fun γ => l < γ.length)))
    (fun p => p.1 ∪ β ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · -- the split of a configuration with level data `β`
    intro I hI
    rw [mem_filter] at hI
    obtain ⟨hI, hlev⟩ := hI
    obtain ⟨hIT, hII⟩ := (mem_indepSets_iff (treeG α)).1 hI
    have hβI : β ⊆ I := fun x hx => by
      rw [← hlev] at hx; exact (mem_filter.1 hx).1
    rw [mem_product]
    refine ⟨(mem_indepSets_iff (treeG α)).2 ⟨fun x hx => ?_, fun x hx y hy =>
      hII x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩,
      (mem_indepSets_iff (treeG α)).2 ⟨fun x hx => ?_, fun x hx y hy =>
      hII x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩⟩
    · obtain ⟨hxI, hxl⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_filter.2 ⟨hIT hxI, hxl⟩, fun s hs hsx => ?_⟩
      have hsne : s ≠ [] := by
        intro h; have := hβl s hs; rw [h] at this; simp at this; omega
      exact hII _ hxI s (hβI hs) (hsx ▸ h2u_adj_parent hsne)
    · obtain ⟨hxI, hxl⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_filter.2 ⟨hIT hxI, hxl⟩, fun s hs hxs => ?_⟩
      have hxne : x ≠ [] := by intro h; rw [h] at hxl; simp at hxl
      exact hII _ (hβI hs) x hxI (hxs ▸ h2u_adj_parent hxne)
  · -- the union of a compatible pair has level data `β`
    rintro ⟨A, B⟩ hp
    rw [mem_product] at hp
    obtain ⟨hA, hB⟩ := hp
    obtain ⟨hAU, hAI⟩ := (mem_indepSets_iff (treeG α)).1 hA
    obtain ⟨hBW, hBI⟩ := (mem_indepSets_iff (treeG α)).1 hB
    have hAl : ∀ x ∈ A, x.length < l := fun x hx => (mem_filter.1 (mem_filter.1 (hAU hx)).1).2
    have hBl : ∀ x ∈ B, l < x.length := fun x hx => (mem_filter.1 (mem_filter.1 (hBW hx)).1).2
    have hAp : ∀ x ∈ A, ∀ s ∈ β, s.dropLast ≠ x := fun x hx => (mem_filter.1 (hAU hx)).2
    have hBp : ∀ x ∈ B, ∀ s ∈ β, x.dropLast ≠ s := fun x hx => (mem_filter.1 (hBW hx)).2
    have hAT : ∀ x ∈ A, x ∈ T := fun x hx => (mem_filter.1 (mem_filter.1 (hAU hx)).1).1
    have hBT : ∀ x ∈ B, x ∈ T := fun x hx => (mem_filter.1 (mem_filter.1 (hBW hx)).1).1
    have hlevset : lev l (A ∪ β ∪ B) = β := by
      ext x
      simp only [lev, mem_filter, mem_union]
      constructor
      · rintro ⟨(hx | hx) | hx, hxl⟩
        · exact absurd hxl (by have := hAl x hx; omega)
        · exact hx
        · exact absurd hxl (by have := hBl x hx; omega)
      · intro hx; exact ⟨Or.inl (Or.inr hx), hβl x hx⟩
    refine mem_filter.2 ⟨(mem_indepSets_iff (treeG α)).2 ⟨fun x hx => ?_, ?_⟩, hlevset⟩
    · rcases mem_union.1 hx with hx | hx
      · rcases mem_union.1 hx with hx | hx
        · exact hAT x hx
        · exact hβT hx
      · exact hBT x hx
    · -- independence of the union
      have hAβ : ∀ x ∈ A, ∀ y ∈ β, ¬ (treeG α).Adj x y := fun x hx y hy hxy => by
        rcases h2u_adj_len hxy with h | h
        · exact hAp x hx y hy (h2u_adj_up hxy h)
        · have := hAl x hx; have := hβl y hy; omega
      have hAB : ∀ x ∈ A, ∀ y ∈ B, ¬ (treeG α).Adj x y := fun x hx y hy hxy => by
        have := hAl x hx; have := hBl y hy
        rcases h2u_adj_len hxy with h | h <;> omega
      have hβB : ∀ x ∈ β, ∀ y ∈ B, ¬ (treeG α).Adj x y := fun x hx y hy hxy => by
        rcases h2u_adj_len hxy with h | h
        · exact hBp y hy x hx (h2u_adj_up hxy h)
        · have := hβl x hx; have := hBl y hy; omega
      have hββ : ∀ x ∈ β, ∀ y ∈ β, ¬ (treeG α).Adj x y := fun x hx y hy hxy => by
        have := hβl x hx; have := hβl y hy
        rcases h2u_adj_len hxy with h | h <;> omega
      intro x hx y hy hxy
      simp only [mem_union] at hx hy
      rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
      · exact hAI x hx y hy hxy
      · exact hAβ x hx y hy hxy
      · exact hAB x hx y hy hxy
      · exact hAβ y hy x hx hxy.symm
      · exact hββ x hx y hy hxy
      · exact hβB x hx y hy hxy
      · exact hAB y hy x hx hxy.symm
      · exact hβB y hy x hx hxy.symm
      · exact hBI x hx y hy hxy
  · -- left inverse
    intro I hI
    rw [mem_filter] at hI
    obtain ⟨-, hlev⟩ := hI
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · rintro ((⟨hx, -⟩ | hx) | ⟨hx, -⟩)
      · exact hx
      · rw [← hlev] at hx; exact (mem_filter.1 hx).1
      · exact hx
    · intro hx
      rcases lt_trichotomy x.length l with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inl (Or.inr (hlev ▸ mem_filter.2 ⟨hx, h⟩))
      · exact Or.inr ⟨hx, h⟩
  · -- right inverse
    rintro ⟨A, B⟩ hp
    rw [mem_product] at hp
    obtain ⟨hA, hB⟩ := hp
    have hAU := ((mem_indepSets_iff (treeG α)).1 hA).1
    have hBW := ((mem_indepSets_iff (treeG α)).1 hB).1
    have hAl : ∀ x ∈ A, x.length < l := fun x hx => (mem_filter.1 (mem_filter.1 (hAU hx)).1).2
    have hBl : ∀ x ∈ B, l < x.length := fun x hx => (mem_filter.1 (mem_filter.1 (hBW hx)).1).2
    simp only [Prod.mk.injEq]
    constructor
    · ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(hx | hx) | hx, hxl⟩
        · exact hx
        · have := hβl x hx; omega
        · have := hBl x hx; omega
      · intro hx; exact ⟨Or.inl (Or.inl hx), hAl x hx⟩
    · ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(hx | hx) | hx, hxl⟩
        · have := hAl x hx; omega
        · have := hβl x hx; omega
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hBl x hx⟩
  · -- the weight factorizes
    intro I hI
    rw [mem_filter] at hI
    obtain ⟨-, hlev⟩ := hI
    have hsplit : I = (I.filter (fun γ => γ.length < l) ∪ β) ∪ I.filter (fun γ => l < γ.length) := by
      ext x
      simp only [mem_union, mem_filter]
      constructor
      · intro hx
        rcases lt_trichotomy x.length l with h | h | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inl (Or.inr (hlev ▸ mem_filter.2 ⟨hx, h⟩))
        · exact Or.inr ⟨hx, h⟩
      · rintro ((⟨hx, -⟩ | hx) | ⟨hx, -⟩)
        · exact hx
        · rw [← hlev] at hx; exact (mem_filter.1 hx).1
        · exact hx
    have hd1 : Disjoint (I.filter (fun γ => γ.length < l)) β := by
      rw [disjoint_left]; intro x hx hxβ
      have := (mem_filter.1 hx).2; have := hβl x hxβ; omega
    have hd2 : Disjoint (I.filter (fun γ => γ.length < l) ∪ β) (I.filter (fun γ => l < γ.length)) := by
      rw [disjoint_left]; intro x hx hx2
      have h2 := (mem_filter.1 hx2).2
      rcases mem_union.1 hx with hx | hx
      · have := (mem_filter.1 hx).2; omega
      · have := hβl x hx; omega
    show (∏ x ∈ I, lam x) * f (I.filter (fun γ => γ.length < l)) =
      (∏ s ∈ β, lam s) * ((∏ x ∈ I.filter (fun γ => l < γ.length), lam x) *
        ((∏ x ∈ I.filter (fun γ => γ.length < l), lam x) * f (I.filter (fun γ => γ.length < l))))
    have hprod : ∏ x ∈ I, lam x = (∏ x ∈ I.filter (fun γ => γ.length < l), lam x) *
        (∏ x ∈ β, lam x) * ∏ x ∈ I.filter (fun γ => l < γ.length), lam x := by
      conv_lhs => rw [hsplit]
      rw [prod_union hd2, prod_union hd1]
    rw [hprod]
    ring

/-- **Markov at a level, normalized**: for a test of the part above the level, the conditional
expectation given `B_l = β` is the Gibbs expectation on `truncPin T l β`. -/
theorem h2u_condLev_upper {T : Finset (List α)} {lam : List α → ℝ}
    (hlam : ∀ v ∈ T, 0 < lam v) {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level T l)
    (f : Finset (List α) → ℝ) :
    condLev T lam l (fun J => f (J.filter (fun γ => γ.length < l))) β =
      hcE (truncPin T l β) lam f := by
  have hβT : β ⊆ T := fun x hx => (mem_filter.1 (hβ hx)).1
  have hc : 0 < (∏ s ∈ β, lam s) * hcZ (h2u_below T l β) lam :=
    mul_pos (prod_pos fun s hs => hlam s (hβT hs))
      (h2u_hcZ_pos fun v hv => hlam v (mem_filter.1 (mem_filter.1 hv).1).1)
  have h1 := h2u_level_markov T lam hβ f
  have h2 := h2u_level_markov T lam hβ (fun _ => 1)
  simp only [mul_one] at h2
  unfold condLev hcE
  rw [h1]
  have e : (∑ I : Cfg T, if lev l I.1 = β then wt T lam I else 0) =
      (∏ s ∈ β, lam s) * hcZ (h2u_below T l β) lam * hcZ (truncPin T l β) lam := by
    rw [h2]; rfl
  rw [e, mul_div_mul_left _ _ hc.ne']

/-- The posterior message is the conditional occupation probability given the level data
(heat §1: "`p_v^*` for the posterior probability with predecessor vacant given the observed
descendants"); at the root, for `0 < l`. -/
theorem h2u_condLev_root {S : Finset (List α)} {lam : List α → ℝ}
    (hlam : ∀ v ∈ S, 0 < lam v) {l : ℕ} (hl : 0 < l) {β : Finset (List α)}
    (hβ : β ⊆ level S l) :
    condLev S lam l (ind []) β = postMsg S lam l β [] := by
  have e : ind ([] : List α) = fun J => ind [] (J.filter (fun γ => γ.length < l)) := by
    funext J
    unfold ind
    by_cases h : ([] : List α) ∈ J
    · rw [if_pos h, if_pos (mem_filter.2 ⟨h, by simpa using hl⟩)]
    · rw [if_neg h, if_neg (fun h' => h (mem_filter.1 h').1)]
  rw [e, h2u_condLev_upper hlam hβ (ind [])]
  unfold postMsg
  rw [if_neg (by simp; omega), occMsg_nil]
  rfl

/-- **The left side of the (H2) identity** is the centred posterior at the root:
`E[σ_o − p_o | B_l = β] = p*_o(β) − p_o = −q_o (H_o(β) − 1)` (heat (H2), (H3): "For the initial
test `p_o^*−p_o`, `U_o=−q_o`"), for `0 < l`. -/
theorem h2u_lhs_eq {S : Finset (List α)} {lam : List α → ℝ}
    (hlam : ∀ v ∈ S, 0 < lam v) {l : ℕ} (hl : 0 < l) {β : Finset (List α)}
    (hβ : β ⊆ level S l) (hq : occMsg S lam [] ≠ 1) :
    condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
      -(1 - occMsg S lam []) * (Hrat S lam l β [] - 1) := by
  rw [h2u_condLev_sub_const hlam hβ, h2u_condLev_root hlam hl hβ]
  unfold Hrat
  have : 1 - occMsg S lam [] ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
  field_simp
  ring

end Markov

/-! ### Part A″. The (H3) density and the transfer to the parent -/

section Density

variable {α : Type u} [Fintype α] [DecidableEq α]

lemma h2u_subtree_truncPin (S : Finset (List α)) (l : ℕ) (β : Finset (List α)) (v : List α) :
    subtree (truncPin S l β) v = truncPin (subtree S v) l β := by
  ext γ; simp only [subtree, truncPin, mem_filter]; tauto

/-- The posterior message of `v` is the conditional occupation probability of `v` under its
descendant law, given the level data below `v`. -/
theorem h2u_postMsg_eq_condLev {S : Finset (List α)} {lam : List α → ℝ}
    (hlam : ∀ v ∈ S, 0 < lam v) {l : ℕ} {v : List α} (hvl : v.length < l)
    {β : Finset (List α)} (hβ : β ⊆ level (subtree S v) l) :
    postMsg S lam l β v = condLev (subtree S v) lam l (ind v) β := by
  have hlam' : ∀ x ∈ subtree S v, 0 < lam x := fun x hx => hlam x (mem_filter.1 hx).1
  have e : ind v = fun J => ind v (J.filter (fun γ => γ.length < l)) := by
    funext J
    unfold ind
    by_cases h : v ∈ J
    · rw [if_pos h, if_pos (mem_filter.2 ⟨h, hvl⟩)]
    · rw [if_neg h, if_neg (fun h' => h (mem_filter.1 h').1)]
  rw [e, h2u_condLev_upper hlam' hβ (ind v)]
  unfold postMsg occMsg
  rw [if_neg (by omega), h2u_subtree_truncPin]
  rfl

lemma h2u_indepSets_erase (T : Finset (List α)) (v : List α) :
    indepSets (treeG α) (T.erase v) = (indepSets (treeG α) T).filter (fun I => v ∉ I) := by
  ext I
  rw [mem_filter, mem_indepSets_iff, mem_indepSets_iff, subset_erase]
  tauto

/-- Configurations avoiding `v` are the configurations of `T.erase v`. -/
lemma h2u_ln_vacant (T : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (v : List α)
    (β : Finset (List α)) :
    h2u_ln T lam l (fun J => 1 - ind v J) β = h2u_lm (T.erase v) lam l β := by
  unfold h2u_ln h2u_lm wt hcWt
  rw [sum_coe_sort (indepSets (treeG α) T)
      (fun I => if lev l I = β then (∏ x ∈ I, lam x) * (1 - ind v I) else 0),
    sum_coe_sort (indepSets (treeG α) (T.erase v))
      (fun I => if lev l I = β then ∏ x ∈ I, lam x else 0),
    h2u_indepSets_erase, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  by_cases hv : v ∈ I
  · simp [ind, hv]
  · simp [ind, hv]

lemma h2u_marg_lt_one {T : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ T, 0 < lam v)
    (x : List α) : marg T lam x < 1 := by
  have hZ := h2u_hcZ_pos hlam
  unfold marg hcE
  rw [div_lt_one hZ]
  unfold hcZ
  have h0 : (∅ : Finset (List α)) ∈ indepSets (treeG α) T := by
    rw [mem_indepSets_iff]; exact ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
  refine sum_lt_sum (fun I _ => ?_) ⟨⟨∅, h0⟩, mem_univ _, ?_⟩
  · have := h2u_wt_pos hlam I
    unfold ind; split_ifs <;> linarith
  · have := h2u_wt_pos hlam ⟨∅, h0⟩
    simp [ind]
    exact this

/-- **The (H3) density at the level of level masses** (heat §1: "relative to the independent
product of the child observation laws the density of the data under the parent law is
`H_v^{-1}=q_v+p_v∏_iH_i`. This follows by splitting according to the spin at `v`"):
`m_v(β) H_v(β) = q_v^{−1} m_⊗(β)`, where `m_v` is the level mass of the descendant law of `v`
and `m_⊗` that of the product law (`v` deleted). -/
theorem h2u_density {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 < lam v)
    {l : ℕ} {v : List α} (hvl : v.length < l) {β : Finset (List α)}
    (hβ : β ⊆ level (subtree S v) l) :
    h2u_lm (subtree S v) lam l β * Hrat S lam l β v =
      (1 - occMsg S lam v)⁻¹ * h2u_lm ((subtree S v).erase v) lam l β := by
  have hlam' : ∀ x ∈ subtree S v, 0 < lam x := fun x hx => hlam x (mem_filter.1 hx).1
  have hm := (h2u_lm_pos hlam' hβ).ne'
  rw [← h2u_ln_vacant]
  unfold Hrat
  rw [h2u_postMsg_eq_condLev hlam hvl hβ, h2u_condLev_eq]
  have e : h2u_ln (subtree S v) lam l (fun J => 1 - ind v J) β =
      h2u_lm (subtree S v) lam l β - h2u_ln (subtree S v) lam l (ind v) β := by
    unfold h2u_ln h2u_lm
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun I _ => ?_
    split_ifs <;> ring
  rw [e]
  field_simp

lemma h2u_level_erase (S : Finset (List α)) {l : ℕ} {v : List α} (hvl : v.length < l) :
    level ((subtree S v).erase v) l = level (subtree S v) l := by
  ext γ
  simp only [level, mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨-, h⟩, hl⟩; exact ⟨h, hl⟩
  · rintro ⟨h, hl⟩; exact ⟨⟨fun e => by rw [e] at hl; omega, h⟩, hl⟩

lemma h2u_occMsg_erase (S : Finset (List α)) (lam : List α → ℝ) {l : ℕ} {v s : List α}
    (hvl : v.length < l) (hs : s.length = l) :
    occMsg ((subtree S v).erase v) lam s = occMsg (subtree S v) lam s := by
  unfold occMsg
  congr 1
  ext γ
  simp only [subtree, mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨⟨fun e => ?_, h⟩, h'⟩
    have := h'.length_le; rw [e] at this; omega

/-- **The (H5) transfer to the parent** (heat §1: "Under the product of child observation laws,
`F(H_v)/H_v` is centered. … A representation by the `Y_s`'s in that child transfers to the parent
by multiplying the coefficient at `s` by `H_v^{(s)}=H_v|_{σ_s=1}`"). A product-law representation
of `G` (on `(subtree S v).erase v`) gives a descendant-law representation of `G·H_v` (on
`subtree S v`) with coefficients `a_s · H_v^{(s)}`, `H_v^{(s)} = H_v(β ∖ s ∪ {s})`. The hypothesis
`H5` is the frozen `h5_ident` at the alphabet `α`. -/
theorem h2u_transfer_parent
    (H5 : ∀ (S : Finset (List α)) (lam : List α → ℝ), (∀ v ∈ S, 0 < lam v) →
      ∀ (l : ℕ) (s : List α), s ∈ level S l → ∀ (A g : Finset (List α) → ℝ),
        hcE S lam (fun J => A ((lev l J).erase s) * Ysh S lam s J * g (lev l J)) =
          (1 - occMsg S lam s) * hcE S lam (fun J => ind s J * A ((lev l J).erase s) *
            (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s))))
    {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 < lam v) {l : ℕ}
    {v : List α} (hvl : v.length < l) (G : Finset (List α) → ℝ)
    (a : List α → Finset (List α) → ℝ)
    (hrep : ∀ β ⊆ level ((subtree S v).erase v) l, G β =
      ∑ s ∈ level ((subtree S v).erase v) l, a s (β.erase s) *
        condLev ((subtree S v).erase v) lam l (Ysh ((subtree S v).erase v) lam s) β) :
    ∀ β ⊆ level (subtree S v) l, G β * Hrat S lam l β v =
      ∑ s ∈ level (subtree S v) l, (a s (β.erase s) * Hrat S lam l (insert s (β.erase s)) v) *
        condLev (subtree S v) lam l (Ysh (subtree S v) lam s) β := by
  have hlam₂ : ∀ x ∈ subtree S v, 0 < lam x := fun x hx => hlam x (mem_filter.1 hx).1
  have hlam₁ : ∀ x ∈ (subtree S v).erase v, 0 < lam x := fun x hx =>
    hlam₂ x (mem_of_mem_erase hx)
  have hq : 1 - occMsg S lam v ≠ 0 := by
    have := h2u_marg_lt_one hlam₂ v
    unfold occMsg at *
    linarith
  have hlev := h2u_level_erase S (l := l) hvl
  refine h2u_transfer hlam₁ hlam₂ hlev (fun s hs => H5 _ lam hlam₁ l s hs)
    (fun s hs => H5 _ lam hlam₂ l s hs) (fun s hs => h2u_occMsg_erase S lam hvl
      (mem_filter.1 hs).2) (fun β => Hrat S lam l β v) (inv_ne_zero hq)
    (fun β hβ => h2u_density hlam hvl (hlev ▸ hβ)) G a hrep

end Density

/-! ### Part A‴. Centring (`E_v H_v = 1`) and the root representation from `h6_rep` -/

section Centring

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Summing a test of the level data over configurations, fibrewise over the level data. -/
lemma h2u_sum_lev (T : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (g : Finset (List α) → ℝ) :
    ∑ I : Cfg T, wt T lam I * g (lev l I.1) =
      ∑ β ∈ (level T l).powerset, h2u_lm T lam l β * g β := by
  have hmap : ∀ I ∈ (univ : Finset (Cfg T)), lev l I.1 ∈ (level T l).powerset := by
    intro I _
    rw [mem_powerset]
    intro x hx
    obtain ⟨hxI, hxl⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨((mem_indepSets_iff (treeG α)).1 I.2).1 hxI, hxl⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun β _ => ?_
  unfold h2u_lm
  rw [sum_mul, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  split_ifs with h
  · rw [h]
  · ring

/-- Configurations avoiding `v`, summed: `Σ_I wt(I)(1 − σ_v) = Z(T ∖ v)`. -/
lemma h2u_sum_vacant (T : Finset (List α)) (lam : List α → ℝ) (v : List α) :
    ∑ I : Cfg T, wt T lam I * (1 - ind v I.1) = hcZ (T.erase v) lam := by
  unfold hcZ wt hcWt
  rw [sum_coe_sort (indepSets (treeG α) T) (fun I => (∏ x ∈ I, lam x) * (1 - ind v I)),
    sum_coe_sort (indepSets (treeG α) (T.erase v)) (fun I => ∏ x ∈ I, lam x),
    h2u_indepSets_erase, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  by_cases hv : v ∈ I
  · simp [ind, hv]
  · simp [ind, hv]

/-- **Centring** (heat §1: "Under the original descendant law, `E H_v = 1`"), for `|v| < l`. -/
theorem h2u_EH {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 < lam v) {l : ℕ}
    {v : List α} (hvl : v.length < l) :
    hcE (subtree S v) lam (fun J => Hrat S lam l (lev l J) v) = 1 := by
  have hlam₂ : ∀ x ∈ subtree S v, 0 < lam x := fun x hx => hlam x (mem_filter.1 hx).1
  have hZ := (h2u_hcZ_pos hlam₂).ne'
  -- `Σ_β m_v(β) H_v(β) = q_v⁻¹ Σ_β m_⊗(β) = q_v⁻¹ Z_⊗`
  have h1 : ∑ I : Cfg (subtree S v), wt (subtree S v) lam I * Hrat S lam l (lev l I.1) v =
      (1 - occMsg S lam v)⁻¹ * hcZ ((subtree S v).erase v) lam := by
    rw [h2u_sum_lev (subtree S v) lam l (fun β => Hrat S lam l β v)]
    rw [sum_congr rfl fun β hβ => h2u_density hlam hvl (mem_powerset.1 hβ), ← mul_sum]
    congr 1
    have := h2u_sum_lev ((subtree S v).erase v) lam l (fun _ => 1)
    simp only [mul_one] at this
    unfold hcZ
    rw [this, h2u_level_erase S hvl]
  -- `q_v Z_v = Z_⊗`
  have h2 : (1 - occMsg S lam v) * hcZ (subtree S v) lam = hcZ ((subtree S v).erase v) lam := by
    rw [← h2u_sum_vacant]
    unfold occMsg marg hcE
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hZ]
    unfold hcZ
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun I _ => ?_
    ring
  have hq : 1 - occMsg S lam v ≠ 0 := by
    have := h2u_marg_lt_one hlam₂ v
    unfold occMsg at *
    linarith
  unfold hcE
  rw [h1, ← h2, mul_comm (1 - occMsg S lam v), ← mul_inv_cancel_left₀ hq (hcZ (subtree S v) lam)]
  field_simp

/-- **The rough-bound family from `h6_rep` (ii) at the root** (C-3 Corollary R: "`|a_s|≤Cd^{−l}
exp(KΣ_{t<l}θ^∞(v_t))`"). The left side of the (H2) identity is the centred root test
`F(H_o) = −q_o(H_o − 1)` (`h2u_lhs_eq`, `h2u_EH`), so `h6_rep` (ii) at `v = o` with `Λ = q_o ≤ 1`
gives a family with the (H2) identity and the rough bound. This is the case `t = 0` of heat §2
("Stop with (H6) at a fixed bounded height `h₀`") and the bounded-level case of `h2u`; it does
**not** give the loss-free `ℓ^b` bound or Lemma B for large `l` (design log §12.h2u). The
hypothesis `H_h6_rep` is verbatim the frozen `h6_rep`. -/
theorem h2u_root_rep
    (H_h6_rep : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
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
                  Real.exp (K * ∑ t ∈ Ioo v.length l, thetaInf d S lam l (s.take t)))))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ l : ℕ, 0 < l →
        ∃ a : List α → Finset (List α) → ℝ,
          (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
            ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
            Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t))) := by
  obtain ⟨C, K, hC, hK, H⟩ := H_h6_rep hd hlo
  refine ⟨C, K, hC, hK, fun α _ _ S lam hT l hl => ?_⟩
  have hlam : ∀ v ∈ S, 0 < lam v := fun v hv => lt_of_lt_of_le hlo (hT.lam_lo v hv)
  by_cases hS : ([] : List α) ∈ S
  · set q := 1 - occMsg S lam [] with hqdef
    have hm := h2u_marg_lt_one hlam []
    have hq0 : 0 ≤ q := by
      have : occMsg S lam [] ≤ 1 := by rw [occMsg_nil]; exact hm.le
      linarith
    have hq1 : q ≤ 1 := by
      have : 0 ≤ occMsg S lam [] := by
        rw [occMsg_nil]; unfold marg hcE
        exact div_nonneg (sum_nonneg fun I _ => mul_nonneg (h2u_wt_pos hlam I).le
          (by unfold ind; split_ifs <;> norm_num)) (h2u_hcZ_pos hlam).le
      linarith
    have hq : occMsg S lam [] ≠ 1 := by rw [occMsg_nil]; exact hm.ne
    set F : ℝ → ℝ := fun x => -q * (x - 1) with hF
    have hFL : ∀ x y, |F x - F y| ≤ q * |x - y| := fun x y => by
      rw [hF]; simp only
      rw [show -q * (x - 1) - -q * (y - 1) = -q * (x - y) by ring, abs_mul, abs_neg,
        abs_of_nonneg hq0]
    have hcent : hcE (subtree S []) lam (fun J => F (Hrat S lam l (lev l J) [])) = 0 := by
      have hE := h2u_EH hlam (v := []) (l := l) (by simpa using hl)
      have e : (fun J => F (Hrat S lam l (lev l J) [])) =
          fun J => -q * Hrat S lam l (lev l J) [] + q := by
        funext J; rw [hF]; ring
      rw [e]
      unfold hcE at hE ⊢
      have hZ := (h2u_hcZ_pos (fun x hx => hlam x (mem_filter.1 hx).1) :
        0 < hcZ (subtree S []) lam).ne'
      rw [div_eq_one_iff_eq hZ] at hE
      rw [div_eq_zero_iff]; left
      have : ∑ I : Cfg (subtree S []), wt (subtree S []) lam I *
          (-q * Hrat S lam l (lev l I.1) [] + q) =
          -q * ∑ I : Cfg (subtree S []), wt (subtree S []) lam I * Hrat S lam l (lev l I.1) [] +
            q * hcZ (subtree S []) lam := by
        unfold hcZ; rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun I _ => ?_; ring
      rw [this, hE]; ring
    obtain ⟨a, hid, hbd⟩ := (H α S lam hT l [] hS (Nat.zero_le _) q hq0).1 F hFL hcent
    rw [subtree_nil] at hid hbd
    refine ⟨a, fun β hβ => ?_, fun β hβ s hs => ?_⟩
    · rw [h2u_lhs_eq hlam hl hβ hq]
      exact hid β hβ
    · have := hbd β hβ s hs
      simp only [List.length_nil, Nat.sub_zero] at this
      rw [show Ico 0 l = range l from (range_eq_Ico l).symm] at this
      refine this.trans ?_
      have hE : 0 ≤ C * ((d : ℝ)⁻¹) ^ l * Real.exp (K * ∑ t ∈ range l,
          thetaInf d S lam l (s.take t)) := by positivity
      calc C * q * ((d : ℝ)⁻¹) ^ l * Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t))
          = q * (C * ((d : ℝ)⁻¹) ^ l * Real.exp (K * ∑ t ∈ range l,
              thetaInf d S lam l (s.take t))) := by ring
        _ ≤ 1 * (C * ((d : ℝ)⁻¹) ^ l * Real.exp (K * ∑ t ∈ range l,
              thetaInf d S lam l (s.take t))) := mul_le_mul_of_nonneg_right hq1 hE
        _ = _ := one_mul _
  · -- the root is not free: both sides vanish
    refine ⟨fun _ _ => 0, fun β hβ => ?_, fun β hβ s hs => ?_⟩
    · simp only [zero_mul, sum_const_zero]
      have hm : occMsg S lam [] = 0 := by
        rw [occMsg_nil]; unfold marg hcE
        rw [div_eq_zero_iff]; left
        refine sum_eq_zero fun I _ => ?_
        have : ([] : List α) ∉ I.1 := fun h => hS ((mem_indepSets_iff _).1 I.2 |>.1 h)
        simp [ind, this]
      unfold condLev
      rw [div_eq_zero_iff]; left
      refine sum_eq_zero fun I _ => ?_
      have : ([] : List α) ∉ I.1 := fun h => hS ((mem_indepSets_iff _).1 I.2 |>.1 h)
      simp [ind, this, hm]
    · simp only [abs_zero]
      positivity

end Centring

/-! ### Part C. The observation level zero -/

section LevelZero

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- **`h2u` at the observation level `l = 0`**: the coefficient `a ≡ 1` satisfies the identity,
the `ℓ^b` bound with any `C ≥ 1` and Lemma B with any `C ≥ 1`, `h₀`, `K`. (At `l = 0` the level is
`{o} ∩ S` and `Y_o = σ_o − p_o`.) -/
lemma h2u_level_zero (d : ℕ) (b : ℝ) (h₀ : ℕ) (C K : ℝ) (hC : 1 ≤ C)
    (S : Finset (List α)) (lam : List α → ℝ) :
    (∀ β ⊆ level S 0, condLev S lam 0 (fun J => ind [] J - occMsg S lam []) β =
      ∑ s ∈ level S 0, (fun _ _ => (1 : ℝ)) s (β.erase s) * condLev S lam 0 (Ysh S lam s) β) ∧
    (∀ β ⊆ level S 0, ∑ s ∈ level S 0,
      ((d : ℝ)⁻¹) ^ 0 * |(d : ℝ) ^ 0 * (fun _ _ => (1 : ℝ)) s (β.erase s)| ^ b ≤ C) ∧
    (∀ β ⊆ level S 0, ∀ s ∈ level S 0, |(fun _ _ => (1 : ℝ)) s (β.erase s)| ≤
      C * ((d : ℝ)⁻¹) ^ 0 * ∑ t ∈ range (0 - h₀ + 1), epsH d C h₀ (0 - t) *
        Real.exp (K * ∑ t' ∈ range t, thetaB d S lam 0 β (s.take t') +
          K * ∑ t' ∈ Ioo t 0, thetaInf d S lam 0 (s.take t'))) := by
  have hlev0 : level S 0 ⊆ {[]} := fun γ hγ => by
    rw [mem_singleton]; exact List.eq_nil_of_length_eq_zero (mem_filter.1 hγ).2
  refine ⟨fun β _ => ?_, fun β _ => ?_, fun β _ s _ => ?_⟩
  · by_cases hS : ([] : List α) ∈ S
    · have hl : level S 0 = {[]} := by
        refine subset_antisymm hlev0 (singleton_subset_iff.2 (mem_filter.2 ⟨hS, rfl⟩))
      rw [hl, sum_singleton, one_mul]
      unfold condLev
      refine congrArg (fun q : ℝ => q / (_ : ℝ)) ?_
      refine sum_congr rfl fun I _ => ?_
      unfold Ysh parInd
      simp
    · have hl : level S 0 = ∅ := by
        refine subset_empty.1 fun γ hγ => ?_
        have := hlev0 hγ
        rw [mem_singleton] at this
        subst this
        exact (hS (mem_filter.1 hγ).1).elim
      rw [hl, sum_empty]
      have hm : occMsg S lam [] = 0 := by
        rw [occMsg_nil]; unfold marg hcE
        rw [div_eq_zero_iff]; left
        refine sum_eq_zero fun I _ => ?_
        have : ([] : List α) ∉ I.1 := fun h => hS ((mem_indepSets_iff _).1 I.2 |>.1 h)
        simp [ind, this]
      unfold condLev
      rw [div_eq_zero_iff]; left
      refine sum_eq_zero fun I _ => ?_
      have : ([] : List α) ∉ I.1 := fun h => hS ((mem_indepSets_iff _).1 I.2 |>.1 h)
      simp [ind, this, hm]
  · simp only [pow_zero, abs_one, Real.one_rpow, sum_const, nsmul_eq_mul, mul_one]
    have : (level S 0).card ≤ 1 := (card_le_card hlev0).trans (by simp)
    calc ((level S 0).card : ℝ) ≤ 1 := by exact_mod_cast this
      _ ≤ C := hC
  · simp only [abs_one, pow_zero, mul_one, Nat.zero_sub, zero_add, range_one, sum_singleton,
      range_zero, sum_empty, mul_zero, Ioo_self, add_zero, Real.exp_zero]
    unfold epsH
    simp only [Nat.zero_le, if_true, mul_one]
    exact hC

end LevelZero

/-! ### Part B. Angle analysis: heat (H7), C-3 Lemma A(a), (H8) -/

section Angle

variable {α : Type u} [Fintype α]

open Real CriticalCounting.Walks.Prop31.Join

/-- `∏ sech = exp(−Σ log cosh)` over any alphabet (`CriticalCounting.prod_sech_eq_exp` on `Fin k`). -/
lemma h2u_prod_sech_eq_exp (y : α → ℝ) :
    ∏ i, (cosh (y i))⁻¹ = exp (-∑ i, log (cosh (y i))) := by
  rw [exp_neg, exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [exp_log (cosh_pos _)]

/-- **The angle chain rule along a line** (C-3 Lemma F: "`∂Y_{v_t}/∂Y_{v_{t+1}}=−√(p_{v_t}p_{v_{t+1}})`"):
`d/dt angA λ (a + t b) = −tanh(angA λ (a+tb)) Σᵢ tanh(aᵢ+tbᵢ) bᵢ`, over any alphabet and any `λ`
(the proof of `CriticalCounting.hasDerivAt_angF_line`, re-run on `α`). -/
lemma h2u_hasDerivAt_angA_line (lam : ℝ) (a b : α → ℝ) (t : ℝ) :
    HasDerivAt (fun t => angA lam (fun i => a i + t * b i))
      (-(tanh (angA lam (fun i => a i + t * b i)) * ∑ i, tanh (a i + t * b i) * b i)) t := by
  have hlin : ∀ i, HasDerivAt (fun t => a i + t * b i) (b i) t := fun i => by
    simpa using ((hasDerivAt_id t).mul_const (b i)).const_add (a i)
  have hlog : ∀ i ∈ (Finset.univ : Finset α),
      HasDerivAt (fun t => log (cosh (a i + t * b i)))
        (sinh (a i + t * b i) * b i / cosh (a i + t * b i)) t := fun i _ =>
    ((hlin i).cosh).log (cosh_pos _).ne'
  have hsum := HasDerivAt.fun_sum hlog
  have hneg : HasDerivAt (fun t => -∑ i, log (cosh (a i + t * b i)))
      (-∑ i, sinh (a i + t * b i) * b i / cosh (a i + t * b i)) t := hsum.neg
  have hexp := hneg.exp
  have hS : HasDerivAt (fun t => ∏ i, (cosh (a i + t * b i))⁻¹)
      ((∏ i, (cosh (a i + t * b i))⁻¹) * -∑ i, tanh (a i + t * b i) * b i) t := by
    have e1 : (fun t => ∏ i, (cosh (a i + t * b i))⁻¹)
        = fun t => exp (-∑ i, log (cosh (a i + t * b i))) := by
      funext t; exact h2u_prod_sech_eq_exp (fun i => a i + t * b i)
    rw [e1]
    convert hexp using 1
    rw [h2u_prod_sech_eq_exp (fun i => a i + t * b i)]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tanh_eq_sinh_div_cosh]; ring
  have h3 : HasDerivAt (fun t => angA lam (fun i => a i + t * b i))
      ((√(1 + (√lam * ∏ i, (cosh (a i + t * b i))⁻¹) ^ 2))⁻¹ •
        (√lam * ((∏ i, (cosh (a i + t * b i))⁻¹) * -∑ i, tanh (a i + t * b i) * b i))) t :=
    (hS.const_mul (√lam)).arsinh
  refine h3.congr_deriv ?_
  rw [smul_eq_mul]
  unfold angA
  rw [tanh_arsinh]
  ring

/-- The straight line in child angles from the baseline `y0` to the posterior `y1` (heat §2:
"Interpolate from baseline to posterior along a straight line in the child angles"). -/
def h2u_line (y0 y1 : α → ℝ) (τ : ℝ) : α → ℝ := fun i => y0 i + τ * (y1 i - y0 i)

/-- **The secant weights** of heat (H7): "Let `w_{vi}` be the integral of `√(p_parent p_child)`
on this segment", `w_{vi} = ∫₀¹ tanh(Y_v(τ)) tanh(Y_i(τ)) dτ` with `Y_v(τ) = angA λ_v (Y(τ))`. -/
def h2u_secW (lam : ℝ) (y0 y1 : α → ℝ) (i : α) : ℝ :=
  ∫ τ in (0 : ℝ)..1, tanh (angA lam (h2u_line y0 y1 τ)) * tanh (h2u_line y0 y1 τ i)

lemma h2u_line_zero (y0 y1 : α → ℝ) : h2u_line y0 y1 0 = y0 := funext fun i => by
  simp [h2u_line]

lemma h2u_line_one (y0 y1 : α → ℝ) : h2u_line y0 y1 1 = y1 := funext fun i => by
  simp [h2u_line]

lemma h2u_continuous_line (y0 y1 : α → ℝ) (i : α) :
    Continuous (fun τ => h2u_line y0 y1 τ i) := by
  unfold h2u_line; fun_prop

lemma h2u_continuous_angA_line (lam : ℝ) (y0 y1 : α → ℝ) :
    Continuous (fun τ => angA lam (h2u_line y0 y1 τ)) :=
  continuous_iff_continuousAt.2 fun τ =>
    (h2u_hasDerivAt_angA_line lam y0 (fun i => y1 i - y0 i) τ).continuousAt

lemma h2u_continuous_integrand (lam : ℝ) (y0 y1 : α → ℝ) (i : α) :
    Continuous (fun τ => tanh (angA lam (h2u_line y0 y1 τ)) * tanh (h2u_line y0 y1 τ i)) :=
  (continuous_rtanh.comp (h2u_continuous_angA_line lam y0 y1)).mul
    (continuous_rtanh.comp (h2u_continuous_line y0 y1 i))

/-- **(H7), FTC form**: `Y*_v − Y_v = −Σᵢ w_{vi}(Y*_i − Y_i)` ("The angular derivative has negative
sign, so summing changes gives …"; `intervalIntegral.integral_eq_sub_of_hasDerivAt`). -/
theorem h2u_angA_secant (lam : ℝ) (y0 y1 : α → ℝ) :
    angA lam y1 - angA lam y0 = -∑ i, h2u_secW lam y0 y1 i * (y1 i - y0 i) := by
  have hder : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun τ => angA lam (h2u_line y0 y1 τ))
      (-(tanh (angA lam (h2u_line y0 y1 τ)) *
        ∑ i, tanh (h2u_line y0 y1 τ i) * (y1 i - y0 i))) τ := fun τ _ =>
    h2u_hasDerivAt_angA_line lam y0 (fun i => y1 i - y0 i) τ
  have hcont : Continuous (fun τ => -(tanh (angA lam (h2u_line y0 y1 τ)) *
      ∑ i, tanh (h2u_line y0 y1 τ i) * (y1 i - y0 i))) := by
    refine ((continuous_rtanh.comp (h2u_continuous_angA_line lam y0 y1)).mul ?_).neg
    exact continuous_finsetSum _ fun i _ =>
      (continuous_rtanh.comp (h2u_continuous_line y0 y1 i)).mul continuous_const
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 1)
  simp only [h2u_line_zero, h2u_line_one] at e
  rw [← e, intervalIntegral.integral_neg]
  congr 1
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum (f := fun i τ => tanh (angA lam (h2u_line y0 y1 τ)) *
      (tanh (h2u_line y0 y1 τ i) * (y1 i - y0 i))) fun i _ =>
    ((continuous_rtanh.comp (h2u_continuous_angA_line lam y0 y1)).mul
      ((continuous_rtanh.comp (h2u_continuous_line y0 y1 i)).mul
        continuous_const)).intervalIntegrable 0 1]
  refine sum_congr rfl fun i _ => ?_
  unfold h2u_secW
  rw [← intervalIntegral.integral_mul_const]
  congr 1; funext τ; ring

/-- **Jensen on `[0,1]`**: `(∫₀¹ f)^b ≤ ∫₀¹ f^b` for continuous `f ≥ 0` and `b ≥ 1` (by the tangent
line at the mean, Bernoulli's inequality `one_add_mul_self_le_rpow_one_add`). -/
theorem h2u_rpow_integral_le {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f τ) {b : ℝ} (hb : 1 ≤ b) :
    (∫ τ in (0 : ℝ)..1, f τ) ^ b ≤ ∫ τ in (0 : ℝ)..1, f τ ^ b := by
  have hb0 : 0 < b := by linarith
  set m := ∫ τ in (0 : ℝ)..1, f τ with hm
  have hm0 : 0 ≤ m := intervalIntegral.integral_nonneg (by norm_num) hf0
  have hfb : Continuous (fun τ => f τ ^ b) := hf.rpow_const (fun _ => Or.inr hb0.le)
  rcases hm0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hb0.ne']
    exact intervalIntegral.integral_nonneg (by norm_num) fun τ hτ => Real.rpow_nonneg (hf0 τ hτ) _
  · have hmb : 0 < m ^ b := Real.rpow_pos_of_pos h b
    have key : ∀ τ ∈ Set.Icc (0 : ℝ) 1, m ^ b + b * (m ^ b / m) * (f τ - m) ≤ f τ ^ b := by
      intro τ hτ
      have hs : -1 ≤ f τ / m - 1 := by have := div_nonneg (hf0 τ hτ) h.le; linarith
      have hB := one_add_mul_self_le_rpow_one_add hs hb
      have e1 : 1 + (f τ / m - 1) = f τ / m := by ring
      rw [e1, Real.div_rpow (hf0 τ hτ) h.le, le_div_iff₀ hmb] at hB
      calc m ^ b + b * (m ^ b / m) * (f τ - m) = (1 + b * (f τ / m - 1)) * m ^ b := by
            field_simp
        _ ≤ f τ ^ b := hB
    have hlin : Continuous (fun τ => m ^ b + b * (m ^ b / m) * (f τ - m)) := by fun_prop
    have i1 : IntervalIntegrable (fun τ => b * (m ^ b / m) * (f τ - m)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hf.sub continuous_const)).intervalIntegrable 0 1
    calc m ^ b = ∫ τ in (0 : ℝ)..1, (m ^ b + b * (m ^ b / m) * (f τ - m)) := by
          rw [intervalIntegral.integral_add (f := fun _ => m ^ b)
              (g := fun τ => b * (m ^ b / m) * (f τ - m)) intervalIntegrable_const i1,
            intervalIntegral.integral_const,
            intervalIntegral.integral_const_mul (b * (m ^ b / m)) (fun τ => f τ - m),
            intervalIntegral.integral_sub (f := f) (g := fun _ => m)
              (hf.intervalIntegrable 0 1) intervalIntegrable_const,
            intervalIntegral.integral_const, ← hm]
          simp
      _ ≤ ∫ τ in (0 : ℝ)..1, f τ ^ b :=
          intervalIntegral.integral_mono_on (by norm_num) (hlin.intervalIntegrable _ _)
            (hfb.intervalIntegrable _ _) key

lemma h2u_line_nonneg {y0 y1 : α → ℝ} (hy0 : ∀ i, 0 ≤ y0 i) (hy1 : ∀ i, 0 ≤ y1 i) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (i : α) : 0 ≤ h2u_line y0 y1 τ i := by
  unfold h2u_line
  have := hy0 i; have := hy1 i; have := hτ.1; have := hτ.2
  nlinarith

lemma h2u_line_le_max (y0 y1 : α → ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (i : α) :
    h2u_line y0 y1 τ i ≤ max (y0 i) (y1 i) := by
  unfold h2u_line
  have h1 := le_max_left (y0 i) (y1 i); have h2 := le_max_right (y0 i) (y1 i)
  have := hτ.1; have := hτ.2
  nlinarith

lemma h2u_min_le_line (y0 y1 : α → ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (i : α) :
    min (y0 i) (y1 i) ≤ h2u_line y0 y1 τ i := by
  unfold h2u_line
  have h1 := min_le_left (y0 i) (y1 i); have h2 := min_le_right (y0 i) (y1 i)
  have := hτ.1; have := hτ.2
  nlinarith

lemma h2u_angA_nonneg (lam : ℝ) (y : α → ℝ) : 0 ≤ angA lam y := by
  unfold angA
  exact arsinh_nonneg_iff.2 (mul_nonneg (Real.sqrt_nonneg _)
    (prod_nonneg fun i _ => inv_nonneg.2 (cosh_pos _).le))

lemma h2u_integrand_nonneg (lam : ℝ) {y0 y1 : α → ℝ} (hy0 : ∀ i, 0 ≤ y0 i)
    (hy1 : ∀ i, 0 ≤ y1 i) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (i : α) :
    0 ≤ tanh (angA lam (h2u_line y0 y1 τ)) * tanh (h2u_line y0 y1 τ i) :=
  mul_nonneg (tanh_nonneg_of (h2u_angA_nonneg _ _))
    (tanh_nonneg_of (h2u_line_nonneg hy0 hy1 hτ i))

lemma h2u_secW_nonneg (lam : ℝ) {y0 y1 : α → ℝ} (hy0 : ∀ i, 0 ≤ y0 i)
    (hy1 : ∀ i, 0 ≤ y1 i) (i : α) : 0 ≤ h2u_secW lam y0 y1 i :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ hτ =>
    h2u_integrand_nonneg lam hy0 hy1 hτ i

/-- **(H7), powered sum, Jensen part**: if the powered row sum of the integrand is at most `M`
at every point of the segment, the powered row sum of the secant weights is at most `M`. -/
theorem h2u_secW_rpow_sum_le (lam : ℝ) {y0 y1 : α → ℝ} (hy0 : ∀ i, 0 ≤ y0 i)
    (hy1 : ∀ i, 0 ≤ y1 i) {b : ℝ} (hb : 1 ≤ b) {M : ℝ}
    (hM : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∑ i, (tanh (angA lam (h2u_line y0 y1 τ)) * tanh (h2u_line y0 y1 τ i)) ^ b ≤ M) :
    ∑ i, h2u_secW lam y0 y1 i ^ b ≤ M := by
  have hb0 : 0 ≤ b := by linarith
  have hc : ∀ i, Continuous (fun τ =>
      (tanh (angA lam (h2u_line y0 y1 τ)) * tanh (h2u_line y0 y1 τ i)) ^ b) := fun i =>
    (h2u_continuous_integrand lam y0 y1 i).rpow_const (fun _ => Or.inr hb0)
  calc ∑ i, h2u_secW lam y0 y1 i ^ b
      ≤ ∑ i, ∫ τ in (0 : ℝ)..1,
          (tanh (angA lam (h2u_line y0 y1 τ)) * tanh (h2u_line y0 y1 τ i)) ^ b :=
        sum_le_sum fun i _ => h2u_rpow_integral_le (h2u_continuous_integrand lam y0 y1 i)
          (fun _ hτ => h2u_integrand_nonneg lam hy0 hy1 hτ i) hb
    _ = ∫ τ in (0 : ℝ)..1,
          ∑ i, (tanh (angA lam (h2u_line y0 y1 τ)) * tanh (h2u_line y0 y1 τ i)) ^ b :=
        (intervalIntegral.integral_finsetSum fun i _ => (hc i).intervalIntegrable 0 1).symm
    _ ≤ ∫ _ in (0 : ℝ)..1, M :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((continuous_finsetSum _ fun i _ => hc i).intervalIntegrable 0 1)
          intervalIntegrable_const hM
    _ = M := by simp

/-- Posterior/baseline occupancies along the segment stay between their endpoint values. -/
lemma h2u_tanh_sq_line_le {y0 y1 : α → ℝ} (hy0 : ∀ i, 0 ≤ y0 i) (hy1 : ∀ i, 0 ≤ y1 i)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (i : α) :
    tanh (h2u_line y0 y1 τ i) ^ 2 ≤ max (tanh (y0 i) ^ 2) (tanh (y1 i) ^ 2) := by
  have h0 := tanh_nonneg_of (h2u_line_nonneg hy0 hy1 hτ i)
  have hm := tanh_le_tanh_of (h2u_line_le_max y0 y1 hτ i)
  rcases max_choice (y0 i) (y1 i) with h | h <;> rw [h] at hm
  · exact le_max_of_le_left (pow_le_pow_left₀ h0 hm 2)
  · exact le_max_of_le_right (pow_le_pow_left₀ h0 hm 2)

lemma h2u_min_le_tanh_sq_line {y0 y1 : α → ℝ} (hy0 : ∀ i, 0 ≤ y0 i) (hy1 : ∀ i, 0 ≤ y1 i)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (i : α) :
    min (tanh (y0 i) ^ 2) (tanh (y1 i) ^ 2) ≤ tanh (h2u_line y0 y1 τ i) ^ 2 := by
  have hm := tanh_le_tanh_of (h2u_min_le_line y0 y1 hτ i)
  rcases min_choice (y0 i) (y1 i) with h | h <;> rw [h] at hm
  · exact min_le_of_left_le (pow_le_pow_left₀ (tanh_nonneg_of (hy0 i)) hm 2)
  · exact min_le_of_right_le (pow_le_pow_left₀ (tanh_nonneg_of (hy1 i)) hm 2)

/-- **(H7), powered sum** (heat (H7): "`Σᵢ w_{vi}^b ≤ d^{1−b}` using (H3) and Jensen's inequality
with (C5)"): from the (C5) row inequality `hc5` over the alphabet (the conclusion of the frozen
`c5_alpha` at `b`, `λ`), applied at every point of the segment. Noninitial rows: at most `d` live
slots, occupancies at most `p̄` at both ends. -/
theorem h2u_secW_c5 {d : ℕ} (hd : 2 ≤ d) {pbar lam b : ℝ} (hb : 1 ≤ b) (hlam : 0 ≤ lam)
    (hc5 : ∀ p : α → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
      (univ.filter (fun i => p i ≠ 0)).card ≤ d →
        (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * Real.sqrt (parOcc lam p * p i)) ^ b ≤ 1)
    {y0 y1 : α → ℝ} (hy0 : ∀ i, 0 ≤ y0 i) (hy1 : ∀ i, 0 ≤ y1 i)
    (hp0 : ∀ i, tanh (y0 i) ^ 2 ≤ pbar) (hp1 : ∀ i, tanh (y1 i) ^ 2 ≤ pbar)
    (hlive : (univ.filter (fun i => y0 i ≠ 0 ∨ y1 i ≠ 0)).card ≤ d) :
    ∑ i, h2u_secW lam y0 y1 i ^ b ≤ (d : ℝ) ^ (1 - b) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine h2u_secW_rpow_sum_le lam hy0 hy1 hb fun τ hτ => ?_
  set p : α → ℝ := fun i => tanh (h2u_line y0 y1 τ i) ^ 2 with hpdef
  have hpb : ∀ i, p i ≤ pbar := fun i =>
    (h2u_tanh_sq_line_le hy0 hy1 hτ i).trans (max_le (hp0 i) (hp1 i))
  have hcard : (univ.filter (fun i => p i ≠ 0)).card ≤ d := by
    refine le_trans (card_le_card fun i hi => ?_) hlive
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    by_contra hc
    push Not at hc
    apply hi
    simp [hpdef, h2u_line, hc.1, hc.2]
  have h := hc5 p (fun i => sq_nonneg _) hpb hcard
  have hrow : ∀ i, Real.sqrt (parOcc lam p * p i) =
      tanh (angA lam (h2u_line y0 y1 τ)) * tanh (h2u_line y0 y1 τ i) := fun i => by
    rw [hpdef, ← tanh_sq_angA hlam, ← mul_pow]
    exact Real.sqrt_sq (h2u_integrand_nonneg lam hy0 hy1 hτ i)
  simp_rw [hrow] at h
  have hsplit : ∀ i, ((d : ℝ) * (tanh (angA lam (h2u_line y0 y1 τ)) *
      tanh (h2u_line y0 y1 τ i))) ^ b =
      (d : ℝ) ^ b * (tanh (angA lam (h2u_line y0 y1 τ)) * tanh (h2u_line y0 y1 τ i)) ^ b :=
    fun i => Real.mul_rpow hdpos.le (h2u_integrand_nonneg lam hy0 hy1 hτ i)
  simp_rw [hsplit, ← mul_sum] at h
  have hdb : 0 < (d : ℝ) ^ b := Real.rpow_pos_of_pos hdpos b
  rw [Real.rpow_sub hdpos, Real.rpow_one, le_div_iff₀ hdb]
  have := (inv_mul_le_iff₀ hdpos).1 h
  linarith

/-- `|∏ aᵢ − ∏ bᵢ| ≤ Σ|aᵢ − bᵢ|` for factors in `[0,1]` (reused:
`CriticalCounting.Walks.HardCore.Check.abs_prod_sub_prod_le`, factors in `[−1,1]`). -/
lemma h2u_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| :=
  CriticalCounting.Walks.HardCore.Check.abs_prod_sub_prod_le s a b
    (fun i hi => abs_le.2 ⟨by linarith [(ha i hi).1], (ha i hi).2⟩)
    (fun i hi => abs_le.2 ⟨by linarith [(hb i hi).1], (hb i hi).2⟩)

/-- **Lipschitz bound of the occupancy recursion**: `|f_λ(p) − f_λ(p')| ≤ λ Σᵢ|pᵢ − p'ᵢ|` on
`[0,1]^α` (C-3 §3, Lemma A: "`|f_{λ_v}(p,…,p)−p| ≤ |p_v−p| + L_fθ`"). -/
theorem h2u_parOcc_lip {lam : ℝ} (hlam : 0 ≤ lam) {p p' : α → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hp' : ∀ i, 0 ≤ p' i ∧ p' i ≤ 1) :
    |parOcc lam p - parOcc lam p'| ≤ lam * ∑ i, |p i - p' i| := by
  set x := ∏ i, (1 - p i) with hx
  set x' := ∏ i, (1 - p' i) with hx'
  have hx0 : 0 ≤ x := prod_nonneg fun i _ => by linarith [(hp i).2]
  have hx0' : 0 ≤ x' := prod_nonneg fun i _ => by linarith [(hp' i).2]
  have hxx : |x - x'| ≤ ∑ i, |p i - p' i| := by
    have := h2u_prod_sub_prod_le univ (fun i => 1 - p i) (fun i => 1 - p' i)
      (fun i _ => ⟨by linarith [(hp i).2], by linarith [(hp i).1]⟩)
      (fun i _ => ⟨by linarith [(hp' i).2], by linarith [(hp' i).1]⟩)
    refine this.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [show (1 - p i) - (1 - p' i) = -(p i - p' i) by ring, abs_neg]
  have h1 : 0 < 1 + lam * x := by positivity
  have h2 : 0 < 1 + lam * x' := by positivity
  have e : parOcc lam p - parOcc lam p' = lam * (x - x') / ((1 + lam * x) * (1 + lam * x')) := by
    unfold parOcc; rw [← hx, ← hx']; field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_nonneg hlam, abs_of_pos (mul_pos h1 h2)]
  rw [div_le_iff₀ (mul_pos h1 h2)]
  have hge : 1 ≤ (1 + lam * x) * (1 + lam * x') := by
    nlinarith [mul_nonneg hlam hx0, mul_nonneg hlam hx0',
      mul_nonneg (mul_nonneg hlam hx0) (mul_nonneg hlam hx0')]
  calc lam * |x - x'| ≤ lam * ∑ i, |p i - p' i| := mul_le_mul_of_nonneg_left hxx hlam
    _ ≤ (lam * ∑ i, |p i - p' i|) * ((1 + lam * x) * (1 + lam * x')) :=
        le_mul_of_one_le_right (mul_nonneg hlam (sum_nonneg fun i _ => abs_nonneg _)) hge

lemma h2u_tanh_sq_le_one (x : ℝ) : tanh x ^ 2 ≤ 1 := by
  have h := abs_tanh_lt_one x
  have : tanh x ^ 2 = |tanh x| ^ 2 := (sq_abs _).symm
  rw [this]
  nlinarith [abs_nonneg (tanh x)]

/-- **C-3 Lemma A(a)** ("if `h(v)≥h₀+1`, then `w_{vc}(B)≤d^{−1}e^{Kθ^B(v)}`. This is the main-product
factor of (H7)"; proof: "every point of the angle segment has child occupancies between the
baseline and posterior values, so they are within `θ` of `p`. The parent satisfies
`|p_v(t)−p|≤(1+2L_f)θ` … Hence `√(p_v(t)p_c(t))≤p(1+Kθ)`"). Slots are dead (both angles `0`) or
have baseline and posterior occupancy within `θ` of `1/d`; the parent baseline is within `θ`
of `1/d`. Then `w_{vi} ≤ d^{−1} exp(Kθ)` with the explicit `K = d(1 + λ_c(d+1))`. -/
theorem h2u_secW_le_exp {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ lamc d)
    (hcard : Fintype.card α ≤ d + 1) {y0 y1 : α → ℝ} (hy0 : ∀ i, 0 ≤ y0 i)
    (hy1 : ∀ i, 0 ≤ y1 i) {θ : ℝ} (hθ : 0 ≤ θ)
    (hkid : ∀ i, (y0 i = 0 ∧ y1 i = 0) ∨
      (|tanh (y0 i) ^ 2 - (d : ℝ)⁻¹| ≤ θ ∧ |tanh (y1 i) ^ 2 - (d : ℝ)⁻¹| ≤ θ))
    (hpar : |parOcc lam (fun i => tanh (y0 i) ^ 2) - (d : ℝ)⁻¹| ≤ θ) (i : α) :
    h2u_secW lam y0 y1 i ≤
      (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * (1 + lamc d * ((d : ℝ) + 1)) * θ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlc : 0 ≤ lamc d := hlam0.trans hlam
  set K := (d : ℝ) * (1 + lamc d * ((d : ℝ) + 1)) with hK
  -- pointwise bound on the segment
  have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      tanh (angA lam (h2u_line y0 y1 τ)) * tanh (h2u_line y0 y1 τ i) ≤
        (d : ℝ)⁻¹ * Real.exp (K * θ) := by
    intro τ hτ
    set p : α → ℝ := fun j => tanh (h2u_line y0 y1 τ j) ^ 2 with hpdef
    set p0 : α → ℝ := fun j => tanh (y0 j) ^ 2 with hp0def
    -- each slot moves by at most 2θ, and live slots stay within θ of 1/d
    have hmove : ∀ j, |p j - p0 j| ≤ 2 * θ := fun j => by
      rcases hkid j with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp [hpdef, hp0def, h2u_line, h0, h1, hθ]
      · have hlo := h2u_min_le_tanh_sq_line hy0 hy1 hτ j
        have hhi := h2u_tanh_sq_line_le hy0 hy1 hτ j
        rw [abs_le] at h0 h1 ⊢
        simp only [hpdef, hp0def]
        constructor
        · rcases min_choice (tanh (y0 j) ^ 2) (tanh (y1 j) ^ 2) with h | h <;> rw [h] at hlo <;>
            linarith [h0.1, h0.2, h1.1, h1.2]
        · rcases max_choice (tanh (y0 j) ^ 2) (tanh (y1 j) ^ 2) with h | h <;> rw [h] at hhi <;>
            linarith [h0.1, h0.2, h1.1, h1.2]
    have hpar' : parOcc lam p ≤ (d : ℝ)⁻¹ + (1 + 2 * lamc d * ((d : ℝ) + 1)) * θ := by
      have hl := h2u_parOcc_lip hlam0 (p := p) (p' := p0)
        (fun j => ⟨sq_nonneg _, h2u_tanh_sq_le_one _⟩)
        (fun j => ⟨sq_nonneg _, h2u_tanh_sq_le_one _⟩)
      have hs : ∑ j, |p j - p0 j| ≤ ((d : ℝ) + 1) * (2 * θ) := by
        calc ∑ j, |p j - p0 j| ≤ ∑ _j : α, 2 * θ := sum_le_sum fun j _ => hmove j
          _ = (Fintype.card α : ℝ) * (2 * θ) := by simp
          _ ≤ ((d : ℝ) + 1) * (2 * θ) := by
              gcongr; exact_mod_cast hcard
      have h3 : lam * ∑ j, |p j - p0 j| ≤ lamc d * (((d : ℝ) + 1) * (2 * θ)) :=
        mul_le_mul hlam hs (sum_nonneg fun j _ => abs_nonneg _) hlc
      rw [abs_le] at hl hpar
      nlinarith [hl.2, hpar.2]
    have hY : tanh (angA lam (h2u_line y0 y1 τ)) ^ 2 = parOcc lam p := tanh_sq_angA hlam0 _
    have hAM : tanh (angA lam (h2u_line y0 y1 τ)) * tanh (h2u_line y0 y1 τ i) ≤
        (tanh (angA lam (h2u_line y0 y1 τ)) ^ 2 + tanh (h2u_line y0 y1 τ i) ^ 2) / 2 := by
      nlinarith [sq_nonneg (tanh (angA lam (h2u_line y0 y1 τ)) - tanh (h2u_line y0 y1 τ i))]
    have hexp : (d : ℝ)⁻¹ + (1 + lamc d * ((d : ℝ) + 1)) * θ ≤ (d : ℝ)⁻¹ * Real.exp (K * θ) := by
      have := Real.add_one_le_exp (K * θ)
      have e : (d : ℝ)⁻¹ + (1 + lamc d * ((d : ℝ) + 1)) * θ = (d : ℝ)⁻¹ * (K * θ + 1) := by
        rw [hK]; field_simp; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left this (inv_nonneg.2 hdpos.le)
    rcases hkid i with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have : h2u_line y0 y1 τ i = 0 := by simp [h2u_line, h0, h1]
      rw [this, tanh_zero, mul_zero]
      exact mul_nonneg (inv_nonneg.2 hdpos.le) (Real.exp_pos _).le
    · have hpi : tanh (h2u_line y0 y1 τ i) ^ 2 ≤ (d : ℝ)⁻¹ + θ := by
        have hhi := h2u_tanh_sq_line_le hy0 hy1 hτ i
        rw [abs_le] at h0 h1
        rcases max_choice (tanh (y0 i) ^ 2) (tanh (y1 i) ^ 2) with h | h <;> rw [h] at hhi <;>
          linarith
      calc tanh (angA lam (h2u_line y0 y1 τ)) * tanh (h2u_line y0 y1 τ i)
          ≤ (tanh (angA lam (h2u_line y0 y1 τ)) ^ 2 + tanh (h2u_line y0 y1 τ i) ^ 2) / 2 := hAM
        _ ≤ (d : ℝ)⁻¹ + (1 + lamc d * ((d : ℝ) + 1)) * θ := by rw [hY]; linarith
        _ ≤ (d : ℝ)⁻¹ * Real.exp (K * θ) := hexp
  calc h2u_secW lam y0 y1 i ≤ ∫ _ in (0 : ℝ)..1, (d : ℝ)⁻¹ * Real.exp (K * θ) :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((h2u_continuous_integrand lam y0 y1 i).intervalIntegrable 0 1)
          intervalIntegrable_const hpt
    _ = (d : ℝ)⁻¹ * Real.exp (K * θ) := by simp

/-- The divided difference of `tanh²` in integral form (the "continuous value at one" of heat
§2's `Φ`): `ddT a b = ∫₀¹ (tanh²)'(a + τ(b−a)) dτ`. -/
def h2u_ddT (a b : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, 2 * tanh (a + τ * (b - a)) * (1 - tanh (a + τ * (b - a)) ^ 2)

/-- `tanh² b − tanh² a = ddT(a,b)·(b − a)` (FTC). -/
theorem h2u_ddT_spec (a b : ℝ) : tanh b ^ 2 - tanh a ^ 2 = h2u_ddT a b * (b - a) := by
  have hder : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun τ => tanh (a + τ * (b - a)) ^ 2)
      (2 * tanh (a + τ * (b - a)) * (1 - tanh (a + τ * (b - a)) ^ 2) * (b - a)) τ := by
    intro τ _
    have hl : HasDerivAt (fun τ => a + τ * (b - a)) (b - a) τ := by
      simpa using ((hasDerivAt_id τ).mul_const (b - a)).const_add a
    have ht := (CriticalCounting.AngularLoss.Warm.tanh_deriv (a + τ * (b - a))).comp τ hl
    refine (ht.fun_pow 2).congr_deriv ?_
    rw [CriticalCounting.one_sub_tanh_sq, inv_pow, one_div]
    simp only [Function.comp, Nat.cast_ofNat]
    ring
  have hc : Continuous (fun τ => 2 * tanh (a + τ * (b - a)) *
      (1 - tanh (a + τ * (b - a)) ^ 2) * (b - a)) := by
    have : Continuous (fun τ => tanh (a + τ * (b - a))) :=
      continuous_rtanh.comp (by fun_prop)
    fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable 0 1)
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at e
  rw [← e, intervalIntegral.integral_mul_const]
  rfl

/-- **(H7), the exact linearization** (heat (H7): "`∏H_i−1=Σ_i(H_i−1)L_i` … using (H3)"). Children
with baseline angles `y0` and posterior angles `y1` (nonnegative), parent `Y = angA λ ·` with
`λ > 0`, and `H_u = (1−p*_u)/(1−p_u)` for the parent and the children (`p = tanh²` of the angle).
Then `∏ᵢ Hᵢ − 1 = Σᵢ (Hᵢ − 1) Lᵢ` with
`Lᵢ = w_{vi} qᵢ ddT(Y_v, Y*_v) / (ddT(yᵢ, y*ᵢ) q_v p_v H_v)` (and `0` on unchanged slots), i.e.
heat's `p_vH_vLᵢ = (Φ_v/Φᵢ) w_{vi}` with `Φ_u = (H_u − 1)/(Y*_u − Y_u) = −ddT_u/q_u`. -/
theorem h2u_H7_identity {lam : ℝ} (hlam : 0 < lam) {y0 y1 : α → ℝ} (hy0 : ∀ i, 0 ≤ y0 i)
    (hy1 : ∀ i, 0 ≤ y1 i) {P0 P1 Hv : ℝ} (hP0d : P0 = tanh (angA lam y0) ^ 2)
    (hP1d : P1 = tanh (angA lam y1) ^ 2) (hHvd : Hv = (1 - P1) / (1 - P0)) :
    ∏ i, (1 - tanh (y1 i) ^ 2) / (1 - tanh (y0 i) ^ 2) - 1 =
      ∑ i, ((1 - tanh (y1 i) ^ 2) / (1 - tanh (y0 i) ^ 2) - 1) *
        (if y1 i = y0 i then 0 else
          h2u_secW lam y0 y1 i * (1 - tanh (y0 i) ^ 2) * h2u_ddT (angA lam y0) (angA lam y1) /
            (h2u_ddT (y0 i) (y1 i) * ((1 - P0) * P0 * Hv))) := by
  have hq : ∀ x : ℝ, 0 < 1 - tanh x ^ 2 := fun x => by
    rw [CriticalCounting.one_sub_tanh_sq]; exact pow_pos (inv_pos.2 (cosh_pos x)) 2
  obtain ⟨Q0, hQ0⟩ : ∃ Q, Q = ∏ i, (1 - tanh (y0 i) ^ 2) := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ Q, Q = ∏ i, (1 - tanh (y1 i) ^ 2) := ⟨_, rfl⟩
  have hQ0p : 0 < Q0 := hQ0 ▸ prod_pos fun i _ => hq _
  have hQ1p : 0 < Q1 := hQ1 ▸ prod_pos fun i _ => hq _
  have hP0 : P0 = lam * Q0 / (1 + lam * Q0) := by
    rw [hP0d, tanh_sq_angA hlam.le, hQ0]; rfl
  have hP1 : P1 = lam * Q1 / (1 + lam * Q1) := by
    rw [hP1d, tanh_sq_angA hlam.le, hQ1]; rfl
  have hA0 : 0 < 1 + lam * Q0 := by positivity
  have hA1 : 0 < 1 + lam * Q1 := by positivity
  have hq0 : 1 - P0 = 1 / (1 + lam * Q0) := by rw [hP0]; field_simp; ring
  have hq1 : 1 - P1 = 1 / (1 + lam * Q1) := by rw [hP1]; field_simp; ring
  have hHv : Hv = (1 + lam * Q0) / (1 + lam * Q1) := by
    rw [hHvd, hq0, hq1]; field_simp
  have hP0pos : 0 < P0 := by rw [hP0]; positivity
  have hHvpos : 0 < Hv := by rw [hHv]; positivity
  have hq0pos : 0 < 1 - P0 := by rw [hq0]; positivity
  -- (H3) in angle form: ∏Hᵢ − 1 = (1 − H_v)/(p_v H_v)
  have hH3 : ∏ i, (1 - tanh (y1 i) ^ 2) / (1 - tanh (y0 i) ^ 2) - 1 = (1 - Hv) / (P0 * Hv) := by
    rw [prod_div_distrib, ← hQ0, ← hQ1, hHv, hP0]
    field_simp
    ring
  -- 1 − H_v through the parent angle change
  have hHv1 : 1 - Hv = h2u_ddT (angA lam y0) (angA lam y1) * (angA lam y1 - angA lam y0) /
      (1 - P0) := by
    rw [← h2u_ddT_spec, ← hP0d, ← hP1d, hHvd]
    field_simp
    ring
  rw [hH3, hHv1, h2u_angA_secant]
  rw [div_div, ← sum_neg_distrib, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : y1 i = y0 i
  · rw [if_pos hi, hi, sub_self]; ring
  · rw [if_neg hi]
    have hspec := h2u_ddT_spec (y0 i) (y1 i)
    have hne : tanh (y1 i) ^ 2 ≠ tanh (y0 i) ^ 2 := by
      intro h
      have h' : tanh (y1 i) = tanh (y0 i) := by
        have := (sq_eq_sq₀ (tanh_nonneg_of (hy1 i)) (tanh_nonneg_of (hy0 i))).1 h
        exact this
      exact hi (Real.tanh_injective h')
    have hdd : h2u_ddT (y0 i) (y1 i) ≠ 0 := by
      intro h0; rw [h0, zero_mul, sub_eq_zero] at hspec; exact hne hspec
    have hsub : y1 i - y0 i = -((1 - tanh (y0 i) ^ 2) *
        ((1 - tanh (y1 i) ^ 2) / (1 - tanh (y0 i) ^ 2) - 1)) / h2u_ddT (y0 i) (y1 i) := by
      rw [eq_div_iff hdd]
      have := hq (y0 i)
      field_simp
      linarith [hspec]
    rw [hsub]
    field_simp

/-- **(H8), the exact one-step derivative** (CORRECTIONS R-G17: "in (H8) use the exact derivative
`∂log H_a/∂log H_i = −p*_a`"). With `H_a = 1/(q_a + p_a ∏_k H_k)` (heat (H3)) and the other children
fixed (`P = p_a ∏_{k≠i} H_k`), in the variable `u = log H_i`: `d log H_a/du = −(1 − q_a H_a)`, and
`1 − q_aH_a = p*_a` is the posterior. -/
theorem h2u_logH_hasDerivAt {q P : ℝ} (hq : 0 < q) (hP : 0 ≤ P) (u : ℝ) :
    HasDerivAt (fun u => Real.log (1 / (q + P * Real.exp u)))
      (-(1 - q * (1 / (q + P * Real.exp u)))) u := by
  have hpos : 0 < q + P * Real.exp u := by positivity
  have hd : HasDerivAt (fun u => q + P * Real.exp u) (P * Real.exp u) u := by
    simpa using ((Real.hasDerivAt_exp u).const_mul P).const_add q
  have h2 : HasDerivAt (fun u => -Real.log (q + P * Real.exp u))
      (-(P * Real.exp u / (q + P * Real.exp u))) u := (hd.log hpos.ne').neg
  have e : (fun u => Real.log (1 / (q + P * Real.exp u))) =
      fun u => -Real.log (q + P * Real.exp u) := by
    funext u; rw [one_div, Real.log_inv]
  rw [e]
  refine h2.congr_deriv ?_
  field_simp
  ring

/-- **(H8), one-step log-Lipschitz bound**: along a change of one child, `|Δ log H_a|` is at most
the supremum of the posterior `p*_a = 1 − q_aH_a` on the segment times `|Δ log H_i|` (heat (H8):
"From (H3) the derivative in this one child has absolute value … `≤κ<1`"; with R-G17, `κ = β`). -/
theorem h2u_logH_lip {q P B : ℝ} (hq : 0 < q) (hP : 0 ≤ P) {u u' : ℝ}
    (hB : ∀ ξ ∈ Set.uIcc u u', 1 - q * (1 / (q + P * Real.exp ξ)) ≤ B) :
    |Real.log (1 / (q + P * Real.exp u)) - Real.log (1 / (q + P * Real.exp u'))| ≤
      B * |u - u'| := by
  set f : ℝ → ℝ := fun u => Real.log (1 / (q + P * Real.exp u)) with hf
  have hnn : ∀ ξ, 0 ≤ 1 - q * (1 / (q + P * Real.exp ξ)) := fun ξ => by
    have hpos : 0 < q + P * Real.exp ξ := by positivity
    rw [sub_nonneg, mul_one_div, div_le_one hpos]
    nlinarith [Real.exp_pos ξ]
  -- reduce to `a ≤ b`
  have key : ∀ a b : ℝ, a ≤ b → (∀ ξ ∈ Set.Icc a b, 1 - q * (1 / (q + P * Real.exp ξ)) ≤ B) →
      |f b - f a| ≤ B * (b - a) := by
    intro a b hab hB'
    rcases hab.eq_or_lt with h | h
    · subst h; simp
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f
        (fun u => -(1 - q * (1 / (q + P * Real.exp u)))) h
        (fun x _ => (h2u_logH_hasDerivAt hq hP x).continuousAt.continuousWithinAt)
        (fun x _ => h2u_logH_hasDerivAt hq hP x)
      have hba : 0 < b - a := by linarith
      have e : f b - f a = -(1 - q * (1 / (q + P * Real.exp c))) * (b - a) := by
        rw [hc']; field_simp
      rw [e, abs_mul, abs_neg, abs_of_nonneg (hnn c), abs_of_pos hba]
      exact mul_le_mul_of_nonneg_right (hB' c ⟨hc.1.le, hc.2.le⟩) hba.le
  rcases le_total u u' with h | h
  · have := key u u' h fun ξ hξ => hB ξ (Set.Icc_subset_uIcc hξ)
    rw [abs_sub_comm, abs_of_nonpos (by linarith : u - u' ≤ 0)]
    simpa [hf] using this.trans_eq (by ring)
  · have := key u' u h fun ξ hξ => hB ξ (Set.Icc_subset_uIcc' hξ)
    rw [abs_of_nonneg (by linarith : 0 ≤ u - u')]
    simpa [hf] using this

end Angle

/-! ### Bridges to the frozen definitions of `SCHeatDefs2` (round 2) -/

section Bridge

variable {α : Type u} [Fintype α] [DecidableEq α]

lemma h2u_line_eq_secLine (y0 y1 : α → ℝ) (τ : ℝ) : h2u_line y0 y1 τ = secLine y0 y1 τ := rfl

lemma h2u_secW_eq_secWt (lam : ℝ) (y0 y1 : α → ℝ) (i : α) :
    h2u_secW lam y0 y1 i = secWt lam y0 y1 i := rfl

end Bridge

end CritFPTAS.SCHeat

import CritFPTAS.SCHeatDefs2
import CritFPTAS.SCHeatN_h6_rep

/-!
# SC-HEAT node `h6_rep_path` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§14 plan, §15 log).
This file proves the frozen v3 statement `CritFPTAS.SCHeat.h6_rep_path` of `SCHeatNodes2.lean`
(restated verbatim as the conclusion of `CritFPTAS.SCHeat.h6_rep_path_proof`; alias
`CritFPTAS.SCHeat.N.h6_rep_path`) from three of its `may_assume` entries, taken as explicit
hypotheses, verbatim the frozen statements at `α : Type` (universe `0`, the universe of
`h6_rep_path`):
* `H_cfg_split` = frozen `cfg_split` (Gibbs factorization at a vertex),
* `H_h3` = frozen `h3` (`H_v = 1/(q_v + p_v ∏ H_{vi})`),
* `H_h5_ident` = frozen `h5_ident` (the (H5) transfer identity).
`tree_rec` and `reroot` (also in `may_assume`) are not used. The file imports only the sorry-free
definitions module `SCHeatDefs2` and the sorry-free round-1 node file `SCHeatN_h6_rep` (never
`SCHeatNodes`/`SCHeatNodes2`). Sorry-free; no new axioms.

## Proof (C-3 §3 "Exact (H6) transfer (no free constant)", (*); heat.md (H6))

The joint induction of `SCHeatN_h6_rep` (`H6R.repII_all`) on `h = l − |v|`, rerun with the exact
path bound `pbnd C Λ T s = CΛ∏_{t∈T} piF(s|_t)` in place of `H6R.bnd`, with the single constant
`C = 1 + λ_c` at every height (no growth: the bound is the exact product, not its `θ`-estimate).
* **(i) from (ii) at the children** (`H6P.repQg`, `H6P.repI_of_p`): the Doob splitting of
  `H6R.repQ`, with the bound kept abstract (a bound `B` that does not depend on the child, at a
  fixed `Λ`); `Ico (|v|+1) l = Ioo |v| l`, so the children's form (ii) gives form (i) at `v` with
  the same constant.
* **(ii) from (i)** (`H6P.repII_of_repI_p`): `G = F(H_v)/H_v` is centred under the product law
  (`H6R.density_inv`); its partial Lipschitz constant in `H_{vi}` is at most
  `Λ·p_v·∏_k max(1, sup H_{vk})·(2 sup H_v − inf H_v)` (`H6P.G_lip_p`, the algebra `H6R.lip_alg`):
  `H_v(β') ≤ sup H_v`, `|F(H_v)| ≤ Λ(sup H_v − inf H_v)` because `F(H_v)` is centred,
  `∏_{k≠i} H_{vk} ≤ ∏_k max(1, sup H_{vk})`. The (H5) transfer (`H6R.transfer`) multiplies the
  coefficient at `s` by `H_v(insert s ·) ≤ sup H_v`. Together: the factor `piF(v)`, and
  `Ico |v| l = insert |v| (Ioo |v| l)`, `s|_{|v|} = v`.
* **Leaf `h = 0`** (`H6R.repII_base` at `K = 0`): `|a| ≤ Λ/q_v ≤ (1+λ_c)Λ = CΛ∏_∅`.
* **Deleted vertex** (`H6R.repII_notMem` at `C = 0`): zero coefficients, and `piF ≥ 0`.

Reused (unchanged, from `SCHeatN_h6_rep`, namespace `CritFPTAS.SCHeat.H6R`): `CfgSplitAt`,
`H3At`, `H5At`, `Rep`, `rep_combine`, `RA`, `RA_empty`, `RA_univ`, `RA_subtree`, `RA_sdiff`,
`RA_mono`, `RA_strict`, `RA_sub`, `mem_RA`, `sub0`, `sub0_strict`, `subtree_sub0`, `fubE'`,
`hcE_congr'`, `hcE_const'`, `hcE_sub`, `abs_hcE_le`, `cfg_sub`, `lev_union`, `lev_sub`,
`lev_cfg_le`, `level_mono`, `level_sub0`, `mem_level`, `mem_subtree`, `subtree_sub`,
`pre_child_eq`, `dropLast_child`, `notMem_of_strict`, `Hrat_local`, `Hrat_nonneg`, `h3_den_pos`,
`occMsg_nonneg`, `density_inv`, `transfer`, `lip_alg`, `bnd`, `repII_base`, `repII_notMem`;
`SCHeatDefs2`: `Hsup`, `Hinf`, `piF`, `Hrat_le_Hsup`, `Hinf_le_Hrat`, `Hinf_le_Hsup`;
`CritFPTAS.lamc_pos`; Mathlib `Finset.Ioo_insert_left`, `Finset.prod_insert`,
`Finset.left_notMem_Ioo`, `Finset.Ico_add_one_left_eq_Ioo`, `Finset.mul_prod_erase`,
`Finset.prod_le_prod₀`, `abs_sub_le_iff`; core `List.prefix_iff_eq_take`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

universe u

namespace CritFPTAS.SCHeat.H6P

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson CritFPTAS.SCHeat.H6R

variable {α : Type u} [Fintype α] [DecidableEq α]

/-! ### The path bound -/

section Path

variable {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ}

/-- The exact path bound `C Λ ∏_{t ∈ T} piF(s|_t)` (C-3 (*)). -/
def pbnd (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (C Λ : ℝ) (T : Finset ℕ)
    (s : List α) : ℝ :=
  C * Λ * ∏ t ∈ T, piF S lam l (s.take t)

/-- The (H6) Lipschitz factor of `F(H_v)/H_v`: `p_v ∏_k max(1, sup H_{vk}) (2 sup H_v − inf H_v)`;
`piF(v)` is this times `sup H_v` (the (H5) transfer factor). -/
def gfac (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (v : List α) : ℝ :=
  occMsg S lam v * (∏ k, max 1 (Hsup S lam l (v ++ [k]))) *
    (2 * Hsup S lam l v - Hinf S lam l v)

lemma piF_eq_gfac (v : List α) : piF S lam l v = gfac S lam l v * Hsup S lam l v := rfl

lemma Hsup_nonneg (hlam : ∀ x ∈ S, 0 < lam x) (u : List α) : 0 ≤ Hsup S lam l u :=
  (Hrat_nonneg hlam l ∅ u).trans (Hrat_le_Hsup S lam (empty_subset _) u)

lemma two_sub_nonneg (hlam : ∀ x ∈ S, 0 < lam x) (u : List α) :
    0 ≤ 2 * Hsup S lam l u - Hinf S lam l u := by
  have h1 := Hsup_nonneg (l := l) hlam u
  have h2 := Hinf_le_Hsup S lam l u
  linarith

lemma prod_max_nonneg (u : List α) : 0 ≤ ∏ k, max 1 (Hsup S lam l (u ++ [k])) :=
  prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)

lemma gfac_nonneg (hlam : ∀ x ∈ S, 0 < lam x) (u : List α) : 0 ≤ gfac S lam l u :=
  mul_nonneg (mul_nonneg (occMsg_nonneg hlam u) (prod_max_nonneg u)) (two_sub_nonneg hlam u)

lemma piF_nonneg' (hlam : ∀ x ∈ S, 0 < lam x) (u : List α) : 0 ≤ piF S lam l u := by
  rw [piF_eq_gfac]; exact mul_nonneg (gfac_nonneg hlam u) (Hsup_nonneg hlam u)

lemma pbnd_nonneg (hlam : ∀ x ∈ S, 0 < lam x) {C Λ : ℝ} (hC : 0 ≤ C) (hΛ : 0 ≤ Λ)
    (T : Finset ℕ) (s : List α) : 0 ≤ pbnd S lam l C Λ T s :=
  mul_nonneg (mul_nonneg hC hΛ) (prod_nonneg fun _ _ => piF_nonneg' hlam _)

lemma pbnd_child (C Λ : ℝ) (v : List α) (i : α) :
    pbnd S lam l C Λ (Ico (v ++ [i]).length l) = pbnd S lam l C Λ (Ioo v.length l) := by
  rw [List.length_append, List.length_singleton, Finset.Ico_add_one_left_eq_Ioo]

/-- A representation with a bound `B` is one with any larger bound. -/
lemma rep_mono {X : Finset (List α)} {f : Finset (List α) → ℝ} {B B' : List α → ℝ}
    (h : Rep X lam l f B) (hB : ∀ s ∈ level X l, B s ≤ B' s) : Rep X lam l f B' := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, h1, fun β hβ s hs => (h2 β hβ s hs).trans (hB s hs)⟩

end Path

/-! ### The two forms with the path bound -/

/-- Form (ii) at `v` with the path bound `CΛ∏_{t∈Ico |v| l} piF(s|_t)`. -/
def RepIIp (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (C : ℝ) (v : List α) : Prop :=
  ∀ Λ : ℝ, 0 ≤ Λ → ∀ f : Finset (List α) → ℝ,
    (∀ β β', β ⊆ level (subtree S v) l → β' ⊆ level (subtree S v) l →
      |f β - f β'| ≤ Λ * |Hrat S lam l β v - Hrat S lam l β' v|) →
    hcE (subtree S v) lam (fun J => f (lev l J)) = 0 →
    Rep (subtree S v) lam l f (pbnd S lam l C Λ (Ico v.length l))

/-- Form (i) at `v` with the path bound `CΛ∏_{t∈Ioo |v| l} piF(s|_t)`. -/
def RepIp (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (C : ℝ) (v : List α) : Prop :=
  ∀ Λ : ℝ, 0 ≤ Λ → ∀ G : Finset (List α) → ℝ,
    (∀ (i : α) (β β' : Finset (List α)), β ⊆ level (sub0 S v) l → β' ⊆ level (sub0 S v) l →
      (∀ s : List α, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
      |G β - G β'| ≤ Λ * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|) →
    hcE (sub0 S v) lam (fun J => G (lev l J)) = 0 →
    Rep (sub0 S v) lam l G (pbnd S lam l C Λ (Ioo v.length l))

/-! ### Form (i) from form (ii) at the children (the Doob step of `H6R.repQ`, generic bound) -/

section Doob

variable {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ}

/-- `H6R.repQ` with an abstract coefficient bound `B` (independent of the child) at a fixed `Λ`. -/
lemma repQg (Hc : CfgSplitAt α) (hlam : ∀ x ∈ S, 0 < lam x) (v : List α) {Λ : ℝ}
    (B : List α → ℝ)
    (hII : ∀ (i : α) (f : Finset (List α) → ℝ),
      (∀ β β', β ⊆ level (subtree S (v ++ [i])) l → β' ⊆ level (subtree S (v ++ [i])) l →
        |f β - f β'| ≤ Λ * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|) →
      hcE (subtree S (v ++ [i])) lam (fun J => f (lev l J)) = 0 →
      Rep (subtree S (v ++ [i])) lam l f B) :
    ∀ (A : Finset α) (G : Finset (List α) → ℝ),
      (∀ i ∈ A, ∀ β β', β ⊆ level (RA (sub0 S v) v A) l → β' ⊆ level (RA (sub0 S v) v A) l →
        (∀ s, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
        |G β - G β'| ≤ Λ * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|) →
      hcE (RA (sub0 S v) v A) lam (fun J => G (lev l J)) = 0 →
      Rep (RA (sub0 S v) v A) lam l G B := by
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
            |a s (β.erase s)| ≤ B s) := by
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
        obtain ⟨a, ha1, ha2⟩ := hII i (fun β => G (β' ∪ β) - Gb β') hlip hcen
        exact ⟨a, fun _ => ⟨ha1, ha2⟩⟩
      · exact ⟨fun _ _ => 0, fun h => absurd h hβ'⟩
    choose a ha using hd
    -- (e) the combined representation
    rw [← hO] at hb1 hb2
    rw [← hO, ← hT] at ha
    exact rep_combine Hc i hXs hXpos G Gb b a _ hb1 hb2
      (fun β' hβ' => (ha β' hβ').1) (fun β' hβ' => (ha β' hβ').2)

/-- **Form (i)** at `v`, with the path bound, from form (ii) at its children. -/
lemma repI_of_p (Hc : CfgSplitAt α) (hlam : ∀ x ∈ S, 0 < lam x) {C : ℝ} (v : List α)
    (hII : ∀ i : α, RepIIp S lam l C (v ++ [i])) : RepIp S lam l C v := by
  intro Λ hΛ G hG hG0
  have hQ := repQg (l := l) Hc hlam v (Λ := Λ) (pbnd S lam l C Λ (Ioo v.length l))
    (fun i f hf hf0 => by
      have := hII i Λ hΛ f hf hf0
      rwa [pbnd_child] at this) univ G
  rw [RA_univ (sub0_strict S v)] at hQ
  exact hQ (fun i _ => hG i) hG0

end Doob

/-! ### Form (ii) from form (i): the exact Lipschitz factor and the (H5) transfer -/

section Step

variable {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ}

/-- The partial Lipschitz constants of `G = F(H_v)/H_v` in the child variables with the actual
values (C-3 §3, "Exact (H6) transfer"): `Λ p_v ∏_k max(1, sup H_{vk}) (2 sup H_v − inf H_v)`. -/
lemma G_lip_p (H3 : H3At α) (hlam : ∀ x ∈ S, 0 < lam x) {v : List α} (hv : v ∈ S)
    (hvl : v.length < l) {Λ : ℝ} (hΛ : 0 ≤ Λ) (f : Finset (List α) → ℝ)
    (hf : ∀ β β', β ⊆ level (subtree S v) l → β' ⊆ level (subtree S v) l →
      |f β - f β'| ≤ Λ * |Hrat S lam l β v - Hrat S lam l β' v|)
    (hfb : ∀ β ⊆ level (subtree S v) l, |f β| ≤ Λ * (Hsup S lam l v - Hinf S lam l v)) :
    ∀ (i : α) (β β' : Finset (List α)), β ⊆ level (sub0 S v) l → β' ⊆ level (sub0 S v) l →
      (∀ s : List α, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
      |f β / Hrat S lam l β v - f β' / Hrat S lam l β' v| ≤
        Λ * gfac S lam l v * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])| := by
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
      ∏ k, max 1 (Hsup S lam l (v ++ [k])) := by
    calc ∏ k ∈ univ.erase i, Hrat S lam l β (v ++ [k])
        ≤ ∏ k ∈ univ.erase i, max 1 (Hsup S lam l (v ++ [k])) :=
          prod_le_prod₀ (fun k _ => Hrat_nonneg hlam l β _)
            fun k _ => (Hrat_le_Hsup S lam hβS _).trans (le_max_right _ _)
      _ ≤ max 1 (Hsup S lam l (v ++ [i])) *
            ∏ k ∈ univ.erase i, max 1 (Hsup S lam l (v ++ [k])) :=
          le_mul_of_one_le_left (prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _))
            (le_max_left _ _)
      _ = ∏ k, max 1 (Hsup S lam l (v ++ [k])) :=
          mul_prod_erase univ (fun k => max 1 (Hsup S lam l (v ++ [k]))) (mem_univ i)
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
      |f β'| ≤ Λ * (2 * Hsup S lam l v - Hinf S lam l v) := by
    have h1 := Hrat_le_Hsup S lam hβ'S v
    rw [hH'] at h1
    have h1' := mul_le_mul_of_nonneg_left h1 hΛ
    have h2 := hfb β' hβ'
    have e : Λ * (2 * Hsup S lam l v - Hinf S lam l v) =
        Λ * Hsup S lam l v + Λ * (Hsup S lam l v - Hinf S lam l v) := by ring
    rw [e]; exact add_le_add h1' h2
  have hN : 0 ≤ Λ * (2 * Hsup S lam l v - Hinf S lam l v) :=
    mul_nonneg hΛ (two_sub_nonneg hlam v)
  rw [hH, hH']
  refine (lip_alg hD hD' ?_ hp0 hA0 hfd hb (mul_le_mul_of_nonneg_left hAle hp0) hN).trans
    (le_of_eq (by unfold gfac; ring))
  rw [hX, hX']; ring

/-- **Form (ii) from form (i)** at a free vertex strictly above the observation level, with the
exact factor `piF(v)`. -/
lemma repII_of_repI_p (Hc : CfgSplitAt α) (H3 : H3At α) (H5 : H5At α)
    (hlam : ∀ x ∈ S, 0 < lam x) {C : ℝ} (hC : 0 ≤ C) {v : List α} (hv : v ∈ S)
    (hvl : v.length < l) (hI : RepIp S lam l C v) : RepIIp S lam l C v := by
  intro Λ hΛ f hf hf0
  have hP : ∀ x ∈ subtree S v, 0 < lam x := fun x hx => hlam x (subtree_sub S v hx)
  -- `|f| ≤ Λ (sup H_v − inf H_v)`: a centred test takes both signs
  have hfb : ∀ β ⊆ level (subtree S v) l, |f β| ≤ Λ * (Hsup S lam l v - Hinf S lam l v) := by
    intro β hβ
    have hβS : β ⊆ level S l := hβ.trans (level_mono (subtree_sub S v) l)
    have e : f β = hcE (subtree S v) lam (fun J => f β - f (lev l J)) := by
      rw [hcE_sub, hcE_const' (φ := fun _ => f β) hP (f β) (fun _ => rfl), hf0, sub_zero]
    rw [e]
    refine abs_hcE_le hP fun I => ?_
    have hIS : lev l I.1 ⊆ level S l := (lev_cfg_le l I).trans (level_mono (subtree_sub S v) l)
    have h1 := Hrat_le_Hsup S lam hβS v
    have h2 := Hinf_le_Hrat S lam hβS v
    have h3 := Hrat_le_Hsup S lam hIS v
    have h4 := Hinf_le_Hrat S lam hIS v
    calc |f β - f (lev l I.1)| ≤ Λ * |Hrat S lam l β v - Hrat S lam l (lev l I.1) v| :=
          hf β _ hβ (lev_cfg_le l I)
      _ ≤ Λ * (Hsup S lam l v - Hinf S lam l v) := mul_le_mul_of_nonneg_left
          (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) hΛ
  have hΛ' : 0 ≤ Λ * gfac S lam l v := mul_nonneg hΛ (gfac_nonneg hlam v)
  have hG0 : hcE (sub0 S v) lam (fun J => f (lev l J) / Hrat S lam l (lev l J) v) = 0 := by
    rw [← density_inv Hc H3 hlam l hv hvl f]; exact hf0
  obtain ⟨a', ha1, ha2⟩ := hI _ hΛ' (fun β => f β / Hrat S lam l β v)
    (G_lip_p H3 hlam hv hvl hΛ f hf hfb) hG0
  refine ⟨fun s γ => a' s γ * Hrat S lam l (insert s γ) v,
    transfer Hc H3 H5 hlam hv hvl f a' ha1, fun β hβ s hs => ?_⟩
  rw [level_sub0 hvl] at ha2
  have h1 := ha2 β hβ s hs
  have hins : insert s (β.erase s) ⊆ level S l := by
    intro γ hγ
    rcases mem_insert.1 hγ with rfl | h
    · exact level_mono (subtree_sub S v) l hs
    · exact level_mono (subtree_sub S v) l (hβ (mem_of_mem_erase h))
  have h2 : |Hrat S lam l (insert s (β.erase s)) v| ≤ Hsup S lam l v := by
    rw [abs_of_nonneg (Hrat_nonneg hlam l _ v)]; exact Hrat_le_Hsup S lam hins v
  have hpre : v <+: s := (mem_subtree.1 (mem_level.1 hs).1).2
  have htake : s.take v.length = v := (List.prefix_iff_eq_take.1 hpre).symm
  calc |a' s (β.erase s) * Hrat S lam l (insert s (β.erase s)) v|
      = |a' s (β.erase s)| * |Hrat S lam l (insert s (β.erase s)) v| := abs_mul _ _
    _ ≤ pbnd S lam l C (Λ * gfac S lam l v) (Ioo v.length l) s * Hsup S lam l v :=
        mul_le_mul h1 h2 (abs_nonneg _) (pbnd_nonneg hlam hC hΛ' _ _)
    _ = pbnd S lam l C Λ (Ico v.length l) s := by
        unfold pbnd
        rw [← Ioo_insert_left hvl, prod_insert left_notMem_Ioo, htake, piF_eq_gfac]
        ring

/-- **The leaf case** `h = 0` (from `H6R.repII_base` at `K = 0`): `|a| ≤ Λ/q_v ≤ (1+λ_c)Λ`. -/
lemma repII_base_p {d : ℕ} (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d)
    {C : ℝ} (hC : 1 + lamc d ≤ C) {v : List α} (hv : v ∈ S) (hvl : v.length = l) :
    RepIIp S lam l C v := by
  intro Λ hΛ f hf hf0
  refine rep_mono (repII_base (d := d) (K := 0) hlam hhi hC hv hvl Λ hΛ f hf hf0)
    fun s _ => le_of_eq ?_
  unfold bnd pbnd
  rw [show l - v.length = 0 by omega, show Ico v.length l = ∅ by rw [hvl]; exact Ico_self l]
  simp

/-- At a deleted vertex form (ii) is trivial (from `H6R.repII_notMem` at `C = 0`). -/
lemma repII_notMem_p (hlam : ∀ x ∈ S, 0 < lam x) {C : ℝ} (hC : 0 ≤ C) {v : List α}
    (hv : v ∉ S) : RepIIp S lam l C v := by
  intro Λ hΛ f hf hf0
  refine rep_mono (repII_notMem (d := 0) (C := 0) (K := 0) hlam le_rfl hv Λ hΛ f hf hf0)
    fun s _ => ?_
  have e : bnd 0 S lam l 0 0 Λ (l - v.length) (Ico v.length l) s = 0 := by
    unfold bnd; rw [zero_mul, zero_mul, zero_mul]
  rw [e]
  exact pbnd_nonneg hlam hC hΛ _ _

/-- **The joint induction** on the height `h = l − |v|`, with the path bound and `C ≥ 1 + λ_c`. -/
lemma repII_all_p {d : ℕ} (Hc : CfgSplitAt α) (H3 : H3At α) (H5 : H5At α)
    (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d) (hd : 2 ≤ d) {C : ℝ}
    (hC : 1 + lamc d ≤ C) :
    ∀ (h : ℕ) (v : List α), v.length ≤ l → l - v.length = h → RepIIp S lam l C v := by
  have hC0 : 0 ≤ C := le_trans (by have := lamc_pos hd; linarith) hC
  intro h
  induction h with
  | zero =>
    intro v hvl hh
    by_cases hv : v ∈ S
    · exact repII_base_p hlam hhi hC hv (by omega)
    · exact repII_notMem_p hlam hC0 hv
  | succ h ih =>
    intro v hvl hh
    by_cases hv : v ∈ S
    · refine repII_of_repI_p Hc H3 H5 hlam hC0 hv (by omega) ?_
      exact repI_of_p Hc hlam v fun i => ih (v ++ [i]) (by simp; omega) (by simp; omega)
    · exact repII_notMem_p hlam hC0 hv

end Step

end CritFPTAS.SCHeat.H6P

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson CritFPTAS.SCHeat.H6R
  CritFPTAS.SCHeat.H6P

/-- **(H6) with C-3's exact path-product bound** (node `h6_rep_path`, frozen v3,
`SCHeatNodes2.lean:68`), from the frozen `cfg_split`, `h3`, `h5_ident` (verbatim, at `α : Type`).
C-3 §3, "Exact (H6) transfer (no free constant)": "A Doob difference keeps this partial constant.
A leaf costs `Λ/q_s`, and the transfer multiplies by `H^{(s)}_v`. Hence
`|a_s|≤(Lip F/q_s)∏_tp_{v_t}S_tH^{(s)}_{v_t}≤C∏_tπ_{v_tv_{t+1}}`. (*)". Constant `C = 1 + λ_c`. -/
theorem h6_rep_path_proof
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (v : List α), v ∈ S →
        v.length ≤ l → ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ F : ℝ → ℝ, (∀ x y, |F x - F y| ≤ Λ * |x - y|) →
          hcE (subtree S v) lam (fun J => F (Hrat S lam l (lev l J) v)) = 0 →
          ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level (subtree S v) l, F (Hrat S lam l β v) =
              ∑ s ∈ level (subtree S v) l, a s (β.erase s) *
                condLev (subtree S v) lam l (Ysh (subtree S v) lam s) β) ∧
            (∀ β ⊆ level (subtree S v) l, ∀ s ∈ level (subtree S v) l,
              |a s (β.erase s)| ≤ C * Λ * ∏ t ∈ Ico v.length l, piF S lam l (s.take t))) ∧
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
              |a s (β.erase s)| ≤ C * Λ * ∏ t ∈ Ioo v.length l, piF S lam l (s.take t))) := by
  have hlc := lamc_pos hd
  refine ⟨1 + lamc d, by linarith, ?_⟩
  intro α _ _ S lam hHT l v hv hvl Λ hΛ
  have Hc : CfgSplitAt α := fun S lam v F => H_cfg_split S lam v F
  have H3 : H3At α := fun S lam hlam l β hβ v hv hvl => H_h3 S lam hlam l β hβ v hv hvl
  have H5 : H5At α := fun S lam hlam l s hs A g => H_h5_ident S lam hlam l s hs A g
  have hlam : ∀ x ∈ S, 0 < lam x := fun x hx => lt_of_lt_of_le hlo (hHT.lam_lo x hx)
  have hall := repII_all_p (l := l) Hc H3 H5 hlam hHT.lam_hi hd (C := 1 + lamc d) le_rfl
  constructor
  · intro F hF hF0
    exact hall (l - v.length) v hvl rfl Λ hΛ (fun β => F (Hrat S lam l β v))
      (fun β β' _ _ => hF _ _) hF0
  · intro hvl' G hG hG0
    exact repI_of_p Hc hlam v
      (fun i => hall (l - (v ++ [i]).length) (v ++ [i]) (by simp; omega) rfl) Λ hΛ G hG hG0

/-- The workflow-standard alias (§11.2 naming) of `h6_rep_path_proof`. -/
alias N.h6_rep_path := h6_rep_path_proof

end CritFPTAS.SCHeat

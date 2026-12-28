import CritFPTAS.SCHeatDefs

/-!
# SC-HEAT node `h1_nbr` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §11.3 (row `h1_nbr`) and
§12.h1_nbr. This file proves the frozen statement `CritFPTAS.SCHeat.h1_nbr` of
`SCHeatNodes.lean:361` (restated verbatim below as the conclusion of `CritFPTAS.SCHeat.N.h1_nbr`,
alias `CritFPTAS.SCHeat.h1_nbr_proof`) from three of its `may_assume` entries, taken as explicit
hypotheses, verbatim the frozen statements (at `α : Type`, the universe at which `h1_nbr` uses
them): `H_h1_root` (`h1_root`), `H_marg_nbr` (`marg_nbr`), `H_reroot` (`reroot`). The other two
entries (`tree_rec`, `cfg_split`) are not needed. It does **not** import `SCHeatNodes`.

## Proof (heat.md §3: "For a neighbor, split off its own descendant innovation with the root vacant,
multiplied by that vacancy indicator, and a bounded multiple of the root difference by the same
one-step identity.")

Write `x = [i]`, `p = p_x = occMsg S lam x`, `σ_o = ind []`.
* **One-step identity.** `σ_o σ_x = 0` on configurations (`[] ∼ [i]`) and `μσ_x = (1−μσ_o)p`
  (`marg_nbr`), so `σ_x − μσ_x = (1−σ_o)(σ_x − p) − p(σ_o − μσ_o)`.
* **Root difference.** `σ_o − μσ_o = Σ_z c⁰_z D_z` by `h1_root` on `S`.
* **Descendant innovation.** `h1_root` on the re-rooted subtree `shiftS S x` (a heat tree by
  `reroot` (1)) gives `σ_{[]} − μ'σ_{[]} = Σ_{z'} c¹_{z'} D'_{z'}`; its root marginal is `p`
  (`occMsg_nil` and `reroot` (3)). Evaluated at the re-rooted part `I' = (I ∩ sub x).drop 1` of a
  configuration `I` with `σ_o = 0`: `σ_{[]}(I') = σ_x(I)`, and `D'_{z.drop 1}(I') = D_z(I)` for
  `x <+: z` (`reroot` (4), and `D_z` only sees `I ∩ sub x` when the root is vacant).
* **Coefficients.** `c_z(J) = 1{x <+: z}(1 − σ_o(J)) c¹_{z.drop 1}(J') − p c⁰_z(J)`, a function of
  `J = I ∖ z` (`z ≠ []` when `x <+: z`, and `(I∖z)' = I' ∖ z.drop 1`).
* **Level bound.** `|d^k c_z| ≤ |d^k A_z| + |d^k c⁰_z|` (`0 ≤ p ≤ 1`), and
  `(s+t)^b ≤ 2^b(s^b+t^b)`. The `c⁰` part is `≤ C₁` (`h1_root` on `S`). For the `A` part the level
  shift `k = m+1 ↦ m` costs `d^b`: `d^{−(m+1)}|d^{m+1}A_z|^b ≤ d^b·d^{−m}|d^m c¹_{z.drop 1}|^b`, and
  `z ↦ z.drop 1` is injective from the level-`(m+1)` sites below `x` into level `m` of
  `shiftS S x`; `h1_root` on `shiftS S x` bounds that sum by `C₁`. Constant
  `C = 2^b(d^b C₁ + C₁)`, depending on `d, λ₋, b` only (P16).
* **Case `[i] ∉ S`.** No case split is needed: the construction is uniform (`σ_x ≡ 0`, `p = 0`).

Reused: `CritFPTAS.SCAn.Poisson.mem_indepSets_iff`, `hcD` (through `hD`); from `SCHeatDefs`
the definitions and `occMsg_nil`; Mathlib `Finset.sum_image`, `Finset.sum_filter`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.single_le_sum`, `Real.rpow_le_rpow`,
`Real.mul_rpow`, `Real.zero_rpow`, `Real.rpow_nonneg`, `pow_le_pow_of_le_one`; core
`List.prefix_iff_eq_append`, `List.prefix_of_prefix_length_le`, `List.IsPrefix.length_le`,
`List.prefix_append`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section H1Nbr

variable {α : Type} [Fintype α] [DecidableEq α]

/-! ### Words below a neighbour of the root -/

/-- A word with prefix `[i]` is `[i] ++ w.drop 1`. -/
lemma h1_nbr_eq_append {i : α} {w : List α} (h : [i] <+: w) : [i] ++ w.drop 1 = w := by
  have := List.prefix_iff_eq_append.1 h
  simpa using this

/-- A word with prefix `[i]` is not the root. -/
lemma h1_nbr_ne_nil {i : α} {w : List α} (h : [i] <+: w) : w ≠ [] := by
  rintro rfl
  exact List.cons_ne_nil _ _ (List.prefix_nil.1 h)

/-- `drop 1` is injective on the words below `[i]`. -/
lemma h1_nbr_drop_inj {i : α} {a b : List α} (ha : [i] <+: a) (hb : [i] <+: b)
    (h : a.drop 1 = b.drop 1) : a = b := by
  rw [← h1_nbr_eq_append ha, ← h1_nbr_eq_append hb, h]

/-- Prefixing preserves adjacency in the tree of words. -/
lemma h1_nbr_adj_append (x : List α) {a b : List α} (h : (treeG α).Adj a b) :
    (treeG α).Adj (x ++ a) (x ++ b) := by
  have h' : treeAdj a b := h
  show treeAdj (x ++ a) (x ++ b)
  rcases h' with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨j, by simp⟩
  · exact Or.inr ⟨j, by simp⟩

/-- The root and its neighbour `[i]` are adjacent. -/
lemma h1_nbr_adj_root (i : α) : (treeG α).Adj [] [i] := by
  show treeAdj [] [i]
  exact Or.inl ⟨i, by simp⟩

/-- A configuration is a subset of its free sites. -/
lemma h1_nbr_sub {T : Finset (List α)} (I : Cfg T) : I.1 ⊆ T :=
  ((mem_indepSets_iff (treeG α)).1 I.2).1

/-- A configuration is independent. -/
lemma h1_nbr_indep {T : Finset (List α)} (I : Cfg T) : IsIndep (treeG α) I.1 :=
  ((mem_indepSets_iff (treeG α)).1 I.2).2

/-! ### The re-rooted part of a configuration -/

/-- The part of `J` below `[i]`, re-rooted at `[i]`: `(J ∩ sub [i]).drop 1`. -/
def h1_nbr_img (i : α) (J : Finset (List α)) : Finset (List α) :=
  (J.filter (fun γ => [i] <+: γ)).image (fun γ => γ.drop 1)

/-- The re-rooted part of a configuration of `S` is a configuration of `shiftS S [i]`. -/
lemma h1_nbr_img_mem (S : Finset (List α)) (i : α) (I : Cfg S) :
    h1_nbr_img i I.1 ∈ indepSets (treeG α) (shiftS S [i]) := by
  rw [mem_indepSets_iff]
  refine ⟨fun y hy => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
    obtain ⟨hwI, hwp⟩ := mem_filter.1 hw
    unfold shiftS
    exact mem_image.2 ⟨w, mem_filter.2 ⟨h1_nbr_sub I hwI, hwp⟩, rfl⟩
  · obtain ⟨wa, hwa, rfl⟩ := mem_image.1 ha
    obtain ⟨wb, hwb, rfl⟩ := mem_image.1 hb
    obtain ⟨hwaI, hwap⟩ := mem_filter.1 hwa
    obtain ⟨hwbI, hwbp⟩ := mem_filter.1 hwb
    have h2 := h1_nbr_adj_append [i] hab
    rw [h1_nbr_eq_append hwap, h1_nbr_eq_append hwbp] at h2
    exact h1_nbr_indep I wa hwaI wb hwbI h2

/-- The root of the re-rooted part is occupied iff `[i]` is. -/
lemma h1_nbr_ind_img (i : α) (J : Finset (List α)) : ind [] (h1_nbr_img i J) = ind [i] J := by
  have hiff : ([] : List α) ∈ h1_nbr_img i J ↔ [i] ∈ J := by
    unfold h1_nbr_img
    constructor
    · intro h
      obtain ⟨w, hw, h0⟩ := mem_image.1 h
      obtain ⟨hwJ, hwp⟩ := mem_filter.1 hw
      have hw' := h1_nbr_eq_append hwp
      rw [h0, List.append_nil] at hw'
      rw [hw']
      exact hwJ
    · intro h
      exact mem_image.2 ⟨[i], mem_filter.2 ⟨h, List.prefix_refl _⟩, rfl⟩
  unfold ind
  by_cases h : [i] ∈ J
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

/-- Erasing a site below `[i]` commutes with re-rooting. -/
lemma h1_nbr_img_erase (i : α) (J : Finset (List α)) {z : List α} (hz : [i] <+: z) :
    h1_nbr_img i (J.erase z) = (h1_nbr_img i J).erase (z.drop 1) := by
  ext y
  simp only [h1_nbr_img, mem_image, mem_filter, mem_erase]
  constructor
  · rintro ⟨w, ⟨⟨hwz, hwJ⟩, hwp⟩, rfl⟩
    exact ⟨fun h => hwz (h1_nbr_drop_inj hwp hz h), w, ⟨hwJ, hwp⟩, rfl⟩
  · rintro ⟨hy, w, ⟨hwJ, hwp⟩, rfl⟩
    exact ⟨w, ⟨⟨fun h => hy (by rw [h]), hwJ⟩, hwp⟩, rfl⟩

/-- With the root vacant, the heat-bath residual at a site below `[i]` only sees the part of the
configuration below `[i]`. -/
lemma h1_nbr_hD_filter (lam : List α → ℝ) (i : α) (J : Finset (List α))
    (hJ : ([] : List α) ∉ J) {z : List α} (hz : [i] <+: z) :
    hD lam z J = hD lam z (J.filter (fun γ => [i] <+: γ)) := by
  have h1 : z ∈ J ↔ z ∈ J.filter (fun γ => [i] <+: γ) := by
    rw [mem_filter]
    exact ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩
  have h2 : (∀ w ∈ J, ¬ (treeG α).Adj z w) ↔
      (∀ w ∈ J.filter (fun γ => [i] <+: γ), ¬ (treeG α).Adj z w) := by
    constructor
    · intro h w hw
      exact h w (mem_filter.1 hw).1
    · intro h w hw hadj
      refine h w (mem_filter.2 ⟨hw, ?_⟩) hadj
      have hadj' : treeAdj z w := hadj
      rcases hadj' with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact hz.trans (List.prefix_append _ _)
      · have hw0 : w ≠ [] := fun h => hJ (h ▸ hw)
        refine List.prefix_of_prefix_length_le hz (List.prefix_append _ _) ?_
        simp only [List.length_singleton]
        exact List.length_pos_iff.2 hw0
  unfold hD hcD
  by_cases ha : z ∈ J
  · rw [if_pos ha, if_pos (h1.1 ha)]
    by_cases hb : ∀ w ∈ J, ¬ (treeG α).Adj z w
    · rw [if_pos hb, if_pos (h2.1 hb)]
    · rw [if_neg hb, if_neg (fun h' => hb (h2.2 h'))]
  · rw [if_neg ha, if_neg (fun h' => ha (h1.2 h'))]
    by_cases hb : ∀ w ∈ J, ¬ (treeG α).Adj z w
    · rw [if_pos hb, if_pos (h2.1 hb)]
    · rw [if_neg hb, if_neg (fun h' => hb (h2.2 h'))]

/-- Sums over the re-rooted subtree are sums over the subtree. -/
lemma h1_nbr_sum_shift (S : Finset (List α)) (i : α) (F : List α → ℝ) :
    ∑ z' ∈ shiftS S [i], F z' = ∑ z ∈ subtree S [i], F (z.drop 1) := by
  unfold shiftS
  rw [sum_image]
  · rfl
  · intro a ha b hb h
    exact h1_nbr_drop_inj (mem_filter.1 ha).2 (mem_filter.1 hb).2 h

/-- The level shift: level-`(m+1)` sites below `[i]` go injectively to level `m` of the
re-rooted subtree. -/
lemma h1_nbr_level_sum (S : Finset (List α)) (i : α) (m : ℕ) (F : List α → ℝ)
    (hF : ∀ γ, 0 ≤ F γ) :
    ∑ z ∈ (level S (m + 1)).filter (fun γ => [i] <+: γ), F (z.drop 1) ≤
      ∑ z' ∈ level (shiftS S [i]) m, F z' := by
  have hinj : Set.InjOn (fun γ : List α => γ.drop 1)
      ((level S (m + 1)).filter (fun γ => [i] <+: γ)) := by
    intro a ha b hb h
    exact h1_nbr_drop_inj (mem_filter.1 ha).2 (mem_filter.1 hb).2 h
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun _ _ _ => hF _)
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
  obtain ⟨hwl, hwp⟩ := mem_filter.1 hw
  obtain ⟨hwS, hwlen⟩ := mem_filter.1 hwl
  refine mem_filter.2 ⟨?_, ?_⟩
  · unfold shiftS
    exact mem_image.2 ⟨w, mem_filter.2 ⟨hwS, hwp⟩, rfl⟩
  · simp [hwlen]

/-! ### Elementary bounds -/

lemma h1_nbr_ind_nonneg (x : List α) (J : Finset (List α)) : 0 ≤ ind x J := by
  unfold ind; split_ifs <;> norm_num

lemma h1_nbr_ind_le_one (x : List α) (J : Finset (List α)) : ind x J ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

/-- Messages are probabilities (activities nonnegative on `S`). -/
lemma h1_nbr_occMsg_mem (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (x : List α) : 0 ≤ occMsg S lam x ∧ occMsg S lam x ≤ 1 := by
  have hTS : subtree S x ⊆ S := filter_subset _ _
  have hw : ∀ I : Cfg (subtree S x), 0 ≤ wt (subtree S x) lam I := fun I =>
    prod_nonneg fun v hv => hlam v (hTS (h1_nbr_sub I hv))
  have h0 : (∅ : Finset (List α)) ∈ indepSets (treeG α) (subtree S x) :=
    (mem_indepSets_iff (treeG α)).2 ⟨empty_subset _, fun y hy => absurd hy (notMem_empty y)⟩
  have hZ : 0 < hcZ (subtree S x) lam := by
    have hle := single_le_sum (f := fun I : Cfg (subtree S x) => wt (subtree S x) lam I)
      (fun I _ => hw I) (mem_univ (⟨∅, h0⟩ : Cfg (subtree S x)))
    have hw1 : wt (subtree S x) lam ⟨∅, h0⟩ = 1 := by simp [wt, hcWt]
    unfold hcZ
    linarith
  unfold occMsg marg hcE
  refine ⟨div_nonneg (sum_nonneg fun I _ => mul_nonneg (hw I) (h1_nbr_ind_nonneg _ _)) hZ.le,
    (div_le_one hZ).2 (sum_le_sum fun I _ => ?_)⟩
  exact mul_le_of_le_one_right (hw I) (h1_nbr_ind_le_one _ _)

/-- `(s+t)^b ≤ 2^b (s^b + t^b)` for `s, t, b ≥ 0`. -/
lemma h1_nbr_add_rpow {b : ℝ} (hb : 0 ≤ b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s + t) ^ b ≤ (2 : ℝ) ^ b * (s ^ b + t ^ b) := by
  have hm : s + t ≤ 2 * max s t := by
    have := le_max_left s t
    have := le_max_right s t
    linarith
  have h1 : (s + t) ^ b ≤ (2 * max s t) ^ b := Real.rpow_le_rpow (by linarith) hm hb
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hs)] at h1
  have h2 : (max s t) ^ b ≤ s ^ b + t ^ b := by
    rcases le_total s t with h | h
    · rw [max_eq_right h]
      linarith [Real.rpow_nonneg hs b]
    · rw [max_eq_left h]
      linarith [Real.rpow_nonneg ht b]
  calc (s + t) ^ b ≤ 2 ^ b * (max s t) ^ b := h1
    _ ≤ 2 ^ b * (s ^ b + t ^ b) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) b)

/-! ### The coefficients -/

/-- The descendant-innovation part: `1{[i] <+: z}(1 − σ_o(J)) c¹_{z.drop 1}(J')`. -/
def h1_nbr_A (i : α) (c1 : List α → Finset (List α) → ℝ) (z : List α) (J : Finset (List α)) :
    ℝ :=
  if [i] <+: z then (1 - ind [] J) * c1 (z.drop 1) (h1_nbr_img i J) else 0

/-- The neighbour coefficients: `c_z(J) = A_z(J) − p c⁰_z(J)`. -/
def h1_nbr_coef (i : α) (p : ℝ) (c0 c1 : List α → Finset (List α) → ℝ) (z : List α)
    (J : Finset (List α)) : ℝ :=
  h1_nbr_A i c1 z J - p * c0 z J

/-- **The one-step identity** (heat.md §3), from the two (H1) root identities. -/
lemma h1_nbr_ident (S : Finset (List α)) (lam : List α → ℝ) (i : α)
    (c0 c1 : List α → Finset (List α) → ℝ)
    (hmarg : marg S lam [i] = (1 - marg S lam []) * occMsg S lam [i])
    (hmsg : marg (shiftS S [i]) (shiftL lam [i]) [] = occMsg S lam [i])
    (hDt : ∀ (γ : List α) (J : Finset (List α)), J ⊆ subtree S [i] →
      hD lam ([i] ++ γ) J = hD (shiftL lam [i]) γ (J.image (fun δ => δ.drop 1)))
    (h0 : ∀ I : Cfg S, ind [] I.1 - marg S lam [] = ∑ z ∈ S, c0 z (I.1.erase z) * hD lam z I.1)
    (h1 : ∀ I : Cfg (shiftS S [i]), ind [] I.1 - marg (shiftS S [i]) (shiftL lam [i]) [] =
      ∑ z ∈ shiftS S [i], c1 z (I.1.erase z) * hD (shiftL lam [i]) z I.1)
    (I : Cfg S) :
    ind [i] I.1 - marg S lam [i] =
      ∑ z ∈ S, h1_nbr_coef i (occMsg S lam [i]) c0 c1 z (I.1.erase z) * hD lam z I.1 := by
  set p := occMsg S lam [i] with hp
  have hsplit : ∑ z ∈ S, h1_nbr_coef i p c0 c1 z (I.1.erase z) * hD lam z I.1 =
      ∑ z ∈ S, h1_nbr_A i c1 z (I.1.erase z) * hD lam z I.1 -
        p * ∑ z ∈ S, c0 z (I.1.erase z) * hD lam z I.1 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by unfold h1_nbr_coef; ring
  rw [hsplit, ← h0 I, hmarg]
  suffices hT1 : ∑ z ∈ S, h1_nbr_A i c1 z (I.1.erase z) * hD lam z I.1 =
      ind [i] I.1 - p + p * ind [] I.1 by
    rw [hT1]; ring
  by_cases hr : ([] : List α) ∈ I.1
  · -- the root is occupied: `σ_x = 0` and every `A`-term vanishes
    have hi : [i] ∉ I.1 := fun hi => h1_nbr_indep I [] hr [i] hi (h1_nbr_adj_root i)
    have hz0 : ∀ z ∈ S, h1_nbr_A i c1 z (I.1.erase z) * hD lam z I.1 = 0 := by
      intro z _
      unfold h1_nbr_A
      by_cases hz : [i] <+: z
      · rw [if_pos hz]
        have he : ind [] (I.1.erase z) = 1 := by
          unfold ind
          rw [if_pos (mem_erase.2 ⟨(h1_nbr_ne_nil hz).symm, hr⟩)]
        rw [he]; ring
      · rw [if_neg hz]; ring
    rw [sum_eq_zero hz0]
    unfold ind
    rw [if_pos hr, if_neg hi]
    ring
  · -- the root is vacant: the `A`-terms are the re-rooted expansion of `σ_x − p`
    have hsubI : I.1.filter (fun γ => [i] <+: γ) ⊆ subtree S [i] := fun w hw =>
      mem_filter.2 ⟨h1_nbr_sub I (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩
    have hA : ∀ z ∈ S, h1_nbr_A i c1 z (I.1.erase z) * hD lam z I.1 =
        if [i] <+: z then c1 (z.drop 1) ((h1_nbr_img i I.1).erase (z.drop 1)) *
          hD (shiftL lam [i]) (z.drop 1) (h1_nbr_img i I.1) else 0 := by
      intro z _
      unfold h1_nbr_A
      by_cases hz : [i] <+: z
      · rw [if_pos hz, if_pos hz]
        have he : ind [] (I.1.erase z) = 0 := by
          unfold ind
          rw [if_neg (fun h => hr (mem_of_mem_erase h))]
        have hDz := hDt (z.drop 1) (I.1.filter (fun γ => [i] <+: γ)) hsubI
        rw [h1_nbr_eq_append hz] at hDz
        rw [he, h1_nbr_img_erase i I.1 hz, h1_nbr_hD_filter lam i I.1 hr hz, hDz]
        unfold h1_nbr_img
        ring
      · rw [if_neg hz, if_neg hz]; ring
    rw [sum_congr rfl hA, ← sum_filter]
    change ∑ z ∈ subtree S [i], c1 (z.drop 1) ((h1_nbr_img i I.1).erase (z.drop 1)) *
        hD (shiftL lam [i]) (z.drop 1) (h1_nbr_img i I.1) = _
    rw [← h1_nbr_sum_shift S i (fun z' => c1 z' ((h1_nbr_img i I.1).erase z') *
      hD (shiftL lam [i]) z' (h1_nbr_img i I.1))]
    have hI := h1 ⟨h1_nbr_img i I.1, h1_nbr_img_mem S i I⟩
    simp only at hI
    rw [← hI, h1_nbr_ind_img, hmsg]
    unfold ind
    rw [if_neg hr]
    ring

/-- The descendant-innovation part of the level bound: the level shift costs `d^b`. -/
lemma h1_nbr_boundA {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 2 ≤ b) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (S : Finset (List α)) (i : α) (c1 : List α → Finset (List α) → ℝ) (I : Cfg S)
    (h1 : ∀ m : ℕ, ∑ z ∈ level (shiftS S [i]) m,
      ((d : ℝ)⁻¹) ^ m * |(d : ℝ) ^ m * c1 z ((h1_nbr_img i I.1).erase z)| ^ b ≤ C₁)
    (k : ℕ) :
    ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * h1_nbr_A i c1 z (I.1.erase z)| ^ b ≤
      (d : ℝ) ^ b * C₁ := by
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hinv0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hdpos.le
  have hinv1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  have hdb : 0 ≤ (d : ℝ) ^ b := Real.rpow_nonneg hdpos.le b
  rcases k with _ | m
  · have hz : ∀ z ∈ level S 0,
        ((d : ℝ)⁻¹) ^ 0 * |(d : ℝ) ^ 0 * h1_nbr_A i c1 z (I.1.erase z)| ^ b = 0 := by
      intro z hz
      have hz0 : z.length = 0 := (mem_filter.1 hz).2
      have hnp : ¬ [i] <+: z := fun h => by
        have := h.length_le
        simp [hz0] at this
      unfold h1_nbr_A
      rw [if_neg hnp, mul_zero, abs_zero, Real.zero_rpow hb0, mul_zero]
    rw [sum_eq_zero hz]
    exact mul_nonneg hdb hC₁
  · set F : List α → ℝ := fun z' =>
      ((d : ℝ)⁻¹) ^ m * |(d : ℝ) ^ m * c1 z' ((h1_nbr_img i I.1).erase z')| ^ b with hF
    have hF0 : ∀ γ, 0 ≤ F γ := fun γ =>
      mul_nonneg (pow_nonneg hinv0 m) (Real.rpow_nonneg (abs_nonneg _) b)
    have hterm : ∀ z ∈ level S (m + 1),
        ((d : ℝ)⁻¹) ^ (m + 1) * |(d : ℝ) ^ (m + 1) * h1_nbr_A i c1 z (I.1.erase z)| ^ b ≤
          if [i] <+: z then (d : ℝ) ^ b * F (z.drop 1) else 0 := by
      intro z _
      unfold h1_nbr_A
      by_cases hz : [i] <+: z
      · rw [if_pos hz, if_pos hz, h1_nbr_img_erase i I.1 hz]
        set e := 1 - ind [] (I.1.erase z) with he
        set Y := c1 (z.drop 1) ((h1_nbr_img i I.1).erase (z.drop 1)) with hY
        have he1 : |e| ≤ 1 := by
          rw [abs_le]
          constructor
          · linarith [h1_nbr_ind_le_one ([] : List α) (I.1.erase z)]
          · linarith [h1_nbr_ind_nonneg ([] : List α) (I.1.erase z)]
        have habs : |(d : ℝ) ^ (m + 1) * (e * Y)| ≤ (d : ℝ) * |(d : ℝ) ^ m * Y| := by
          have hq : 0 ≤ (d : ℝ) * |(d : ℝ) ^ m * Y| := mul_nonneg hdpos.le (abs_nonneg _)
          calc |(d : ℝ) ^ (m + 1) * (e * Y)| = |e| * ((d : ℝ) * |(d : ℝ) ^ m * Y|) := by
                simp only [abs_mul, abs_pow, Nat.abs_cast]
                ring
            _ ≤ 1 * ((d : ℝ) * |(d : ℝ) ^ m * Y|) := mul_le_mul_of_nonneg_right he1 hq
            _ = (d : ℝ) * |(d : ℝ) ^ m * Y| := one_mul _
        have hr : |(d : ℝ) ^ (m + 1) * (e * Y)| ^ b ≤ (d : ℝ) ^ b * |(d : ℝ) ^ m * Y| ^ b := by
          rw [← Real.mul_rpow hdpos.le (abs_nonneg _)]
          exact Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)
        have hpw : ((d : ℝ)⁻¹) ^ (m + 1) ≤ ((d : ℝ)⁻¹) ^ m :=
          pow_le_pow_of_le_one hinv0 hinv1 (Nat.le_succ m)
        calc ((d : ℝ)⁻¹) ^ (m + 1) * |(d : ℝ) ^ (m + 1) * (e * Y)| ^ b
            ≤ ((d : ℝ)⁻¹) ^ m * ((d : ℝ) ^ b * |(d : ℝ) ^ m * Y| ^ b) :=
              mul_le_mul hpw hr (Real.rpow_nonneg (abs_nonneg _) b) (pow_nonneg hinv0 m)
          _ = (d : ℝ) ^ b * F (z.drop 1) := by rw [hF]; ring
      · rw [if_neg hz, if_neg hz, mul_zero, abs_zero, Real.zero_rpow hb0, mul_zero]
    calc ∑ z ∈ level S (m + 1),
          ((d : ℝ)⁻¹) ^ (m + 1) * |(d : ℝ) ^ (m + 1) * h1_nbr_A i c1 z (I.1.erase z)| ^ b
        ≤ ∑ z ∈ level S (m + 1), if [i] <+: z then (d : ℝ) ^ b * F (z.drop 1) else 0 :=
          sum_le_sum hterm
      _ = (d : ℝ) ^ b * ∑ z ∈ (level S (m + 1)).filter (fun γ => [i] <+: γ), F (z.drop 1) := by
          rw [sum_filter, mul_sum]
          refine sum_congr rfl fun z _ => ?_
          split_ifs <;> ring
      _ ≤ (d : ℝ) ^ b * ∑ z' ∈ level (shiftS S [i]) m, F z' :=
          mul_le_mul_of_nonneg_left (h1_nbr_level_sum S i m F hF0) hdb
      _ ≤ (d : ℝ) ^ b * C₁ := mul_le_mul_of_nonneg_left (h1 m) hdb

/-- **The level bound** for the neighbour coefficients. -/
lemma h1_nbr_bound {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 2 ≤ b) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (S : Finset (List α)) (i : α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c0 c1 : List α → Finset (List α) → ℝ) (I : Cfg S) (k : ℕ)
    (h0 : ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c0 z (I.1.erase z)| ^ b ≤ C₁)
    (h1 : ∀ m : ℕ, ∑ z ∈ level (shiftS S [i]) m,
      ((d : ℝ)⁻¹) ^ m * |(d : ℝ) ^ m * c1 z ((h1_nbr_img i I.1).erase z)| ^ b ≤ C₁) :
    ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * h1_nbr_coef i p c0 c1 z (I.1.erase z)| ^ b ≤
      (2 : ℝ) ^ b * ((d : ℝ) ^ b * C₁ + C₁) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hb0 : 0 ≤ b := by linarith
  have hdk : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ k := pow_nonneg (inv_nonneg.2 hdpos.le) k
  have h2b : (0 : ℝ) ≤ (2 : ℝ) ^ b := Real.rpow_nonneg (by norm_num) b
  have hterm : ∀ z ∈ level S k,
      ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * h1_nbr_coef i p c0 c1 z (I.1.erase z)| ^ b ≤
        (2 : ℝ) ^ b * (((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * h1_nbr_A i c1 z (I.1.erase z)| ^ b +
          ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c0 z (I.1.erase z)| ^ b) := by
    intro z _
    set A := h1_nbr_A i c1 z (I.1.erase z)
    set B := c0 z (I.1.erase z)
    have habs : |(d : ℝ) ^ k * h1_nbr_coef i p c0 c1 z (I.1.erase z)| ≤
        |(d : ℝ) ^ k * A| + |(d : ℝ) ^ k * B| := by
      unfold h1_nbr_coef
      rw [show (d : ℝ) ^ k * (A - p * B) = (d : ℝ) ^ k * A - p * ((d : ℝ) ^ k * B) by ring]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg hp0]
      exact mul_le_of_le_one_left (abs_nonneg _) hp1
    have hr := (Real.rpow_le_rpow (abs_nonneg _) habs hb0).trans
      (h1_nbr_add_rpow hb0 (abs_nonneg ((d : ℝ) ^ k * A)) (abs_nonneg ((d : ℝ) ^ k * B)))
    calc ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * h1_nbr_coef i p c0 c1 z (I.1.erase z)| ^ b
        ≤ ((d : ℝ)⁻¹) ^ k * ((2 : ℝ) ^ b * (|(d : ℝ) ^ k * A| ^ b + |(d : ℝ) ^ k * B| ^ b)) :=
          mul_le_mul_of_nonneg_left hr hdk
      _ = _ := by ring
  calc _ ≤ ∑ z ∈ level S k, (2 : ℝ) ^ b *
        (((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * h1_nbr_A i c1 z (I.1.erase z)| ^ b +
          ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c0 z (I.1.erase z)| ^ b) := sum_le_sum hterm
    _ = (2 : ℝ) ^ b *
        (∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * h1_nbr_A i c1 z (I.1.erase z)| ^ b +
          ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c0 z (I.1.erase z)| ^ b) := by
        rw [← sum_add_distrib, mul_sum]
    _ ≤ (2 : ℝ) ^ b * ((d : ℝ) ^ b * C₁ + C₁) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (h1_nbr_boundA hd hb hC₁ S i c1 I h1 k) h0) h2b

end H1Nbr

set_option linter.unusedVariables false in
/-- **(H1) for a neighbour of the root** (node `h1_nbr`; verbatim restatement of the frozen
statement), from the frozen statements `h1_root`, `marg_nbr`, `reroot` (hypotheses `H_h1_root`,
`H_marg_nbr`, `H_reroot`; the last two at `α : Type`). heat.md (H1): "The same estimate holds for
a spin adjacent to `o`, with distances still measured from `o`"; §3: "For a neighbor, split off its
own descendant innovation with the root vacant, multiplied by that vacancy indicator, and a bounded
multiple of the root difference by the same one-step identity." -/
theorem h1_nbr
    (H_h1_root : ∀ {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo),
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C))
    (H_marg_nbr : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (i : α),
      marg S lam [i] = (1 - marg S lam []) * occMsg S lam [i])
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
        HeatTree d lamLo S lam → ∀ i : α, ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg S, ind [i] I.1 - marg S lam [i] =
            ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C) := by
  obtain ⟨ρ, hρ, H⟩ := H_h1_root hd hlo
  refine ⟨ρ, hρ, fun b hb hbρ => ?_⟩
  obtain ⟨C₁, hC₁, HC⟩ := H b hb hbρ
  have hdb : (0 : ℝ) ≤ (d : ℝ) ^ b := Real.rpow_nonneg (Nat.cast_nonneg d) b
  refine ⟨(2 : ℝ) ^ b * ((d : ℝ) ^ b * C₁ + C₁),
    mul_nonneg (Real.rpow_nonneg (by norm_num) b) (add_nonneg (mul_nonneg hdb hC₁) hC₁),
    fun α _ _ S lam hT i => ?_⟩
  have hlam0 : ∀ v ∈ S, 0 ≤ lam v := fun v hv => hlo.le.trans (hT.lam_lo v hv)
  obtain ⟨c0, hc0id, hc0b⟩ := HC α S lam hT
  have hR := H_reroot S lam [i]
  obtain ⟨c1, hc1id, hc1b⟩ := HC α (shiftS S [i]) (shiftL lam [i]) (hR.1 d lamLo hT)
  have hmsg : marg (shiftS S [i]) (shiftL lam [i]) [] = occMsg S lam [i] := by
    rw [← occMsg_nil, ← hR.2.2.1 [], List.append_nil]
  obtain ⟨hp0, hp1⟩ := h1_nbr_occMsg_mem S lam hlam0 [i]
  refine ⟨h1_nbr_coef i (occMsg S lam [i]) c0 c1, fun I => ?_, fun I k => ?_⟩
  · exact h1_nbr_ident S lam i c0 c1 (H_marg_nbr S lam hlam0 i) hmsg hR.2.2.2 hc0id hc1id I
  · exact h1_nbr_bound hd hb hC₁ S i hp0 hp1 c0 c1 I k (hc0b I k)
      (fun m => hc1b ⟨h1_nbr_img i I.1, h1_nbr_img_mem S i I⟩ m)

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

set_option linter.unusedVariables false in
/-- **(H1) for a neighbour of the root**: alias of `N.h1_nbr` under the name requested by the
prover task (`CritFPTAS.SCHeat.h1_nbr_proof`), with the same type: the frozen statement of
`h1_nbr` from the frozen statements of `h1_root`, `marg_nbr` and `reroot` (hypotheses at
`α : Type`). -/
theorem h1_nbr_proof
    (H_h1_root : ∀ {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo),
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C))
    (H_marg_nbr : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (i : α),
      marg S lam [i] = (1 - marg S lam []) * occMsg S lam [i])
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
        HeatTree d lamLo S lam → ∀ i : α, ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg S, ind [i] I.1 - marg S lam [i] =
            ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C) :=
  N.h1_nbr H_h1_root H_marg_nbr H_reroot hd hlo

end CritFPTAS.SCHeat

import CriticalCounting.Walks.Prop31.Away.TwoHaz
import CriticalCounting.Walks.Prop31.Away.Jextra

/-!
# Away/Split: joined words `ξ = ω γ⃖` and the split sums of their hazards (B4.3.6, first part)

Lane L14 (paper §9.3 "The two return terms", blueprint B4.3.5–B4.3.6, review R-B4b). Paper:

> Both bounds in (eq:twohazards) are independent of the split at `v`. They can thus multiply the
> entire sum in (eq:sharing). Now fix `ξ, j`. Its suffix determines `γ` and the combined weight is
> `d^{-|ξ|}`. Drop all remaining restrictions except simplicity. Summing over `j` costs at most a
> constant times the two sums in (eq:hazard), one in each direction.

## Objects (head-first lists; `H` = current graph)
* `Fret H d W g ω`: the split-free return weight of a joined word `ω : x → y_s` given the
  continuation state `g = [y_s, …, y_0]`: `0` unless `ξ = g.tail.reverse ++ ω` is simple, and then
  `r(g, W) + Σ_{h < |ω|-1} d^{-h} r(ω.drop h, W)` (= `r_s(γ)` + the bound of `twohaz`).
* `splitF H d W ξ s = r((ξ.take (s+1)).reverse, W) + Σ_{h < |ξ|-1-s} d^{-h} r(ξ.drop (s+h), W)`.
* `Wd H x y`: the simple paths `x → y` in `H` (all lengths).

## Results
* `twohaz_free`: (eq:twohazards) in split-free form, `q_p(y) ≤ Σ_{h < |ω|-1} d^{-h} r(ω.drop h, W)`.
* `splitF_sum`: `Σ_{s ≤ t} splitF ξ s ≤ hzRevSum + 2 hzSum` for `ξ ∈ spaths H t x` (`d ≥ 2`): the
  first parts are exactly L3's reversed hazard sum, the second ones are reindexed forward hazards.
* **`joined_le`**: for the continuation from a directed root `⟨R, a, ι⟩` (`R ⊆ S_*`),
  `Σ_{s<N} Σ_γ µ(γ) Σ_{ω ∈ Wd x y_γ} d^{-(|ω|-1)} Fret(g_γ, ω) ≤
     Σ_{t<n} Σ_{ξ ∈ spaths t x, head a} d^{-t} (hzRevSum + 2 hzSum)(ξ)`
  (`(γ, ω) ↦ ξ` is injective at fixed `s`; weights multiply to `d^{-|ξ|}`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry CriticalCounting.Walks.Prop31.Geom

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {d : ℕ}

variable (H d) in
/-- The split-free return weight of a joined word. -/
def Fret (W : ℕ) (g ω : List V) : ℝ :=
  if (g.tail.reverse ++ ω).Nodup then
    hz H d g W + ∑ h ∈ range (ω.length - 1), ((d : ℝ) ^ h)⁻¹ * hz H d (ω.drop h) W
  else 0

variable (H d) in
/-- The split sum of a word at the split `s`. -/
def splitF (W : ℕ) (ξ : List V) (s : ℕ) : ℝ :=
  hz H d (ξ.take (s + 1)).reverse W +
    ∑ h ∈ range (ξ.length - 1 - s), ((d : ℝ) ^ h)⁻¹ * hz H d (ξ.drop (s + h)) W

variable (H) in
/-- The simple paths `x → y` of `H`. -/
def Wd (x y : V) : Finset (List V) :=
  (range (Fintype.card V)).biUnion fun j => (spaths H j x).filter fun l => l.head? = some y

/-- **(eq:twohazards), split-free form.** -/
theorem twohaz_free (hd : 1 ≤ d) (hdeg : ∀ x, H.degree x ≤ d + 1) {Q Pl : List V} {v y : V}
    (hOm : Q ++ v :: Pl ∈ SP H) (hy : (Q ++ v :: Pl).head? = some y) (W : ℕ) :
    qp H d Pl.toFinset v W y ≤ ∑ h ∈ range ((Q ++ v :: Pl).length - 1),
      ((d : ℝ) ^ h)⁻¹ * hz H d ((Q ++ v :: Pl).drop h) W := by
  refine (twohaz hd hdeg hOm hy W).trans ?_
  refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by simp)) fun h hh _ => ?_
  have hlt : h < (Q ++ v :: Pl).length := by simp at hh ⊢; omega
  exact mul_nonneg (by positivity) (hz_nonneg hd hdeg (drop_mem_SP hOm hlt) W)

/-- Geometric sum `Σ_{h<n} d^{-h} ≤ 2` for `d ≥ 2`. -/
lemma geom_le_two (hd : 2 ≤ d) (n : ℕ) : ∑ h ∈ range n, ((d : ℝ) ^ h)⁻¹ ≤ 2 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : ∀ h, ((d : ℝ) ^ h)⁻¹ ≤ ((2 : ℝ)⁻¹) ^ h := fun h => by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hdR) h
  refine (sum_le_sum fun h _ => h1 h).trans ?_
  have := geom_sum_eq (show (2 : ℝ)⁻¹ ≠ 1 by norm_num) n
  rw [this]
  have : 0 ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  nlinarith

/-- **The split sums are charged by the two hazard sums of `ξ`.** -/
theorem splitF_sum (hd : 2 ≤ d) (hdeg : ∀ x, H.degree x ≤ d + 1) {x : V} {t : ℕ} {ξ : List V}
    (hξ : ξ ∈ spaths H t x) (W : ℕ) :
    ∑ s ∈ range (t + 1), splitF H d W ξ s ≤ hzRevSum H d [x] W ξ + 2 * hzSum H d [x] W ξ := by
  have hd1 : 1 ≤ d := by omega
  have hlen : ξ.length = t + 1 := (mem_spaths.1 hξ).1
  have hξSP : ξ ∈ SP H := mem_SP_of_mem_ext (mem_SP.2 ⟨by simp, by simp, by simp⟩) hξ
  have hdep : depth [x] ξ = t := by unfold depth; simp [hlen]
  have hX : ∀ k, k ≤ t → 0 ≤ hz H d (ξ.drop k) W := fun k hk =>
    hz_nonneg hd1 hdeg (drop_mem_SP hξSP (by omega)) W
  unfold splitF
  rw [sum_add_distrib]
  refine add_le_add (le_of_eq ?_) ?_
  · -- reversed hazards: exactly L3's reversed hazard sum
    unfold hzRevSum
    rw [hdep]
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_range.1 hs
    have hw : word [x] ξ = ξ.reverse := by
      unfold word
      rw [List.take_of_length_le (by simp [hlen])]
    rw [hw, List.reverse_take, hlen]
    congr 2; omega
  · -- forward hazards, reindexed
    have hfwd : hzSum H d [x] W ξ = ∑ k ∈ range (t + 1), hz H d (ξ.drop k) W := by
      unfold hzSum stAt
      rw [hdep, ← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      congr 2; have := mem_range.1 hk; omega
    rw [hfwd]
    set X : ℕ → ℝ := fun k => hz H d (ξ.drop k) W
    have e1 : ∀ s ∈ range (t + 1), ∑ h ∈ range (ξ.length - 1 - s), ((d : ℝ) ^ h)⁻¹ * X (s + h) =
        ∑ h ∈ range (t + 1), if h < t - s then ((d : ℝ) ^ h)⁻¹ * X (s + h) else 0 := by
      intro s _
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext h; simp [hlen]; omega
    rw [sum_congr rfl e1, sum_comm]
    have e2 : ∀ h ∈ range (t + 1), ∑ s ∈ range (t + 1),
        (if h < t - s then ((d : ℝ) ^ h)⁻¹ * X (s + h) else 0) ≤
        ((d : ℝ) ^ h)⁻¹ * ∑ k ∈ range (t + 1), X k := by
      intro h _
      rw [← sum_filter, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← sum_image (f := X) (g := fun s => s + h) (fun _ _ _ _ e => by simpa using e)]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun k hk _ => hX k (by simp at hk; omega)
      intro k hk
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hk
      simp at hs ⊢; omega
    refine (sum_le_sum e2).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (geom_le_two hd _)
      (sum_nonneg fun k hk => hX k (by simp at hk; omega))

lemma reverse_take_mem_SP {ξ : List V} (hξ : ξ ∈ SP H) {s : ℕ} (hs : s < ξ.length) :
    (ξ.take (s + 1)).reverse ∈ SP H := by
  obtain ⟨-, hnd, hc⟩ := mem_SP.1 hξ
  refine mem_SP.2 ⟨?_, List.nodup_reverse.2 (hnd.sublist (List.take_sublist _ _)), ?_⟩
  · intro h
    rw [List.reverse_eq_nil_iff, List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · subst h; simp at hs
  · exact List.isChain_reverse.2 ((hc.take (s + 1)).imp fun a b h => h.symm)

lemma splitF_nonneg (hd : 1 ≤ d) (hdeg : ∀ x, H.degree x ≤ d + 1) {ξ : List V} (hξ : ξ ∈ SP H)
    (W : ℕ) {s : ℕ} (hs : s < ξ.length) : 0 ≤ splitF H d W ξ s := by
  unfold splitF
  refine add_nonneg (hz_nonneg hd hdeg (reverse_take_mem_SP hξ hs) W)
    (sum_nonneg fun h hh => mul_nonneg (by positivity) (hz_nonneg hd hdeg
      (drop_mem_SP hξ (by simp at hh; omega)) W))

section Joined

variable {G : SimpleGraph V} [DecidableRel G.Adj] (P : PortNumbering G d)

/-- The joined word of a continuation state `g = y :: g'` and a path `ω` ending at `y`. -/
def joinW (g ω : List V) : List V := g.tail.reverse ++ ω

lemma joinW_data {Sst : Finset V} {g ω : List V} {a y x : V} {s j : ℕ}
    (hg : g ∈ spaths (Geom.onSet G Sst) s a) (hgy : g.head? = some y)
    (hω : ω ∈ spaths (Geom.onSet G Sst) j x) (hωy : ω.head? = some y)
    (hnd : (joinW g ω).Nodup) :
    joinW g ω ∈ spaths (Geom.onSet G Sst) (s + j) x ∧ (joinW g ω).head? = some a ∧
      ((joinW g ω).take (s + 1)).reverse = g ∧
      (∀ h, (joinW g ω).drop (s + h) = ω.drop h) ∧ (joinW g ω).length = s + j + 1 := by
  obtain ⟨hgl, hga, hgnd, hgc⟩ := mem_spaths.1 hg
  obtain ⟨hωl, hωx, -, hωc⟩ := mem_spaths.1 hω
  obtain ⟨g', rfl⟩ : ∃ g', g = y :: g' := by
    cases g with
    | nil => simp at hgy
    | cons b g' => simp at hgy; exact ⟨g', by rw [hgy]⟩
  have hg'l : g'.length = s := by simp at hgl; omega
  have hlen : (joinW (y :: g') ω).length = s + j + 1 := by simp [joinW, hg'l, hωl]; omega
  have htake : (joinW (y :: g') ω).take (s + 1) = (y :: g').reverse := by
    obtain ⟨ω', rfl⟩ : ∃ ω', ω = y :: ω' := by
      cases ω with
      | nil => simp at hωy
      | cons b ω' => simp at hωy; exact ⟨ω', by rw [hωy]⟩
    simp only [joinW, List.tail_cons, List.reverse_cons]
    rw [show g'.reverse ++ y :: ω' = (g'.reverse ++ [y]) ++ ω' by simp,
      List.take_append_of_le_length (by simp [hg'l]), List.take_of_length_le (by simp [hg'l])]
  have hdrop : ∀ h, (joinW (y :: g') ω).drop (s + h) = ω.drop h := by
    intro h
    simp only [joinW, List.tail_cons]
    rw [List.drop_append, List.length_reverse, hg'l, List.drop_eq_nil_of_le (by simp [hg'l]),
      List.nil_append]
    congr 1; omega
  refine ⟨?_, ?_, by rw [htake, List.reverse_reverse], hdrop, hlen⟩
  · rw [mem_spaths]
    refine ⟨by rw [hlen], hωx.trans (List.suffix_append _ _), hnd, ?_⟩
    simp only [joinW, List.tail_cons]
    rw [List.isChain_append]
    obtain ⟨hyg, hg'c⟩ := List.isChain_cons.1 hgc
    refine ⟨List.isChain_reverse.2 (hg'c.imp fun a b h => h.symm), hωc, ?_⟩
    intro u hu w hw
    rw [List.getLast?_reverse] at hu
    rw [hωy] at hw; cases hw
    exact (hyg u hu).symm
  · simp only [joinW, List.tail_cons]
    cases g' with
    | nil =>
      simp only [List.reverse_nil, List.nil_append, hωy]
      have : [y].getLast? = some a := by
        have := hga; rw [List.singleton_suffix_iff_getLast?_eq_some] at this; exact this
      simpa using this
    | cons b g'' =>
      rw [List.head?_append_of_ne_nil _ (by simp), List.head?_reverse]
      have := hga; rw [List.singleton_suffix_iff_getLast?_eq_some] at this
      rwa [List.getLast?_cons_cons] at this

end Joined

end CriticalCounting.Walks.Prop31.Away

import CritFPTAS.WalksLowerF

/-!
# Two-point bound (green.tex proof of eq. `lostflow`)

`Pr(v, w ∈ P) ≤ h(v) G(v,w) + h(w) G(w,v)`: split at the earlier visit; the part of the display
between the two visits is a simple path of weight `≤ d^{-length}`.
-/

namespace CritFPTAS
namespace Walks

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

/-- Prefixes ending at `w` that contain `v` weigh at most `h(v) G(v,w)`. -/
lemma prefix_pair_le (hd : 1 ≤ d) (a v w : V) (hvw : v ≠ w) :
    ∑ τ ∈ (liveSet G a).filter (fun τ => τ.head? = some w ∧ v ∈ τ), liveWt d τ ≤
      visit G d a v * greenFn G d v w := by
  set T := (liveSet G a).filter (fun τ => τ.head? = some w ∧ v ∈ τ)
  set A := (liveSet G a).filter (fun l => l.head? = some v)
  set Bs := (liveSet G v).filter (fun l => l.head? = some w)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  -- the split
  set φ : List V → List V × List V := fun τ => (τ.drop (τ.idxOf v), τ.take (τ.idxOf v + 1))
  have hmem : ∀ τ ∈ T, φ τ ∈ A ×ˢ Bs ∧
      liveWt d τ ≤ liveWt d (φ τ).1 * ((d : ℝ)⁻¹) ^ ((φ τ).2.length - 1) := by
    intro τ hτ
    simp only [T, Finset.mem_filter, mem_liveSet] at hτ
    obtain ⟨hl, hh, hv⟩ := hτ
    set i := τ.idxOf v
    have hi : i < τ.length := List.idxOf_lt_length_iff.2 hv
    have hτi : τ[i] = v := List.getElem_idxOf hi
    have hi0 : i ≠ 0 := by
      intro h0
      have : τ.head? = some v := by
        rw [List.head?_eq_getElem?, show (0 : ℕ) = i from h0.symm, List.getElem?_eq_getElem hi, hτi]
      rw [hh] at this; exact hvw (Option.some.inj this).symm
    have hdrop_ne : τ.drop i ≠ [] := by simp; omega
    have hdrop : IsLive G a (τ.drop i) := live_of_suffix hl (List.drop_suffix _ _) hdrop_ne
    have hdh : (τ.drop i).head? = some v := by
      rw [List.head?_drop, List.getElem?_eq_getElem hi, hτi]
    have htake : IsLive G v (τ.take (i + 1)) := by
      refine ⟨?_, hl.2.1.sublist (List.take_sublist _ _), hl.2.2.take _⟩
      rw [List.getLast?_take, if_neg (by omega), show i + 1 - 1 = i by omega,
        List.getElem?_eq_getElem hi, hτi]; rfl
    have hth : (τ.take (i + 1)).head? = some w := by
      rw [List.head?_take, if_neg (by omega)]; exact hh
    refine ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨(mem_liveSet G).2 hdrop, hdh⟩,
      Finset.mem_filter.2 ⟨(mem_liveSet G).2 htake, hth⟩⟩, ?_⟩
    -- weights
    simp only [φ, List.length_take]
    rw [show min (i + 1) τ.length - 1 = i by omega]
    have hlen : τ.length = (τ.length - i) + i := by omega
    unfold liveWt
    rw [List.length_drop, if_neg (by omega)]
    have hinv0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
    by_cases h1 : τ.length - i ≤ 1
    · rw [if_pos h1, one_mul]
      have : τ.length - 2 = i - 1 := by omega
      rw [this]
      have hi1 : i = (i - 1) + 1 := by omega
      calc ((d : ℝ) + 1)⁻¹ * (d : ℝ)⁻¹ ^ (i - 1) ≤ (d : ℝ)⁻¹ * (d : ℝ)⁻¹ ^ (i - 1) := by
            gcongr; linarith
        _ = (d : ℝ)⁻¹ ^ i := by rw [hi1, pow_succ']; simp
    · rw [if_neg h1, mul_assoc, ← pow_add, show τ.length - i - 2 + i = τ.length - 2 by omega]
  have hinj : Set.InjOn φ (T : Set (List V)) := by
    intro τ hτ τ' hτ' h
    simp only [φ, Prod.mk.injEq] at h
    have e : ∀ x : List V, x ∈ T → x = (x.take (x.idxOf v + 1)).dropLast ++ x.drop (x.idxOf v) := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2.2
      have hi : x.idxOf v < x.length := List.idxOf_lt_length_iff.2 hx'
      rw [List.take_add_one, List.getElem?_eq_getElem hi]
      simp only [Option.toList_some, List.dropLast_concat, List.take_append_drop]
    rw [e τ (Finset.mem_coe.1 hτ), e τ' (Finset.mem_coe.1 hτ'), h.1, h.2]
  calc ∑ τ ∈ T, liveWt d τ
      ≤ ∑ τ ∈ T, liveWt d (φ τ).1 * ((d : ℝ)⁻¹) ^ ((φ τ).2.length - 1) :=
        Finset.sum_le_sum fun τ hτ => (hmem τ hτ).2
    _ = ∑ x ∈ T.image φ, liveWt d x.1 * ((d : ℝ)⁻¹) ^ (x.2.length - 1) :=
        (Finset.sum_image (f := fun x : List V × List V =>
          liveWt d x.1 * ((d : ℝ)⁻¹) ^ (x.2.length - 1)) hinj).symm
    _ ≤ ∑ x ∈ A ×ˢ Bs, liveWt d x.1 * ((d : ℝ)⁻¹) ^ (x.2.length - 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          mul_nonneg (liveWt_nonneg d _) (by positivity)
        intro x hx; obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hx; exact (hmem τ hτ).1
    _ = visit G d a v * greenFn G d v w := by
        rw [Finset.sum_product, greenFn_symm, greenFn, visit, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only
        rw [← Finset.mul_sum, sum_path_eq_sum_live G (fun n => ((d : ℝ)⁻¹) ^ n) w v]

open Classical in
lemma disp_pair_eq (a v w : V) :
    ∑ l ∈ liveSet G a, disp G d l *
      (if ∃ τ, τ <:+ l ∧ τ.head? = some w ∧ v ∈ τ then (1 : ℝ) else 0) =
    ∑ τ ∈ (liveSet G a).filter (fun τ => τ.head? = some w ∧ v ∈ τ), liveWt d τ := by
  have := sum_prefix_eq_disp (G := G) (d := d) a
    (fun τ => if τ.head? = some w ∧ v ∈ τ then (1 : ℝ) else 0)
  rw [Finset.sum_filter]
  have e0 : ∑ τ ∈ liveSet G a, (if τ.head? = some w ∧ v ∈ τ then liveWt d τ else 0) =
      ∑ τ ∈ liveSet G a, liveWt d τ * (if τ.head? = some w ∧ v ∈ τ then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
  rw [e0, this]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hll := (mem_liveSet G).1 hl
  have e : ∑ τ ∈ liveSet G a, (if τ <:+ l then
      (if τ.head? = some w ∧ v ∈ τ then (1 : ℝ) else 0) else 0) =
      ∑ τ ∈ liveSet G a, (if τ <:+ l ∧ τ.head? = some w ∧ v ∈ τ then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun τ _ => by
      by_cases h0 : τ <:+ l <;> by_cases h1 : τ.head? = some w <;> by_cases h2 : v ∈ τ <;>
        simp [h0, h1, h2]
  rw [e]
  by_cases hq : ∃ τ, τ <:+ l ∧ τ.head? = some w ∧ v ∈ τ
  · rw [count_suffix_head hll w (fun τ => v ∈ τ) hq, if_pos hq]
  · rw [count_suffix_head_zero w (fun τ => v ∈ τ) _ hq, if_neg hq]

omit [Fintype V] [DecidableRel G.Adj] in
lemma mem_drop_idx {l : List V} {x y : V} (hx : x ∈ l) (hy : y ∈ l)
    (hle : l.idxOf x ≤ l.idxOf y) : y ∈ l.drop (l.idxOf x) := by
  have hi : l.idxOf y < l.length := List.idxOf_lt_length_iff.2 hy
  have key : ∀ k (hk : k < l.length), l.idxOf x ≤ k → l[k] ∈ l.drop (l.idxOf x) := by
    intro k hk hk'
    have h2 : k - l.idxOf x < (l.drop (l.idxOf x)).length := by rw [List.length_drop]; omega
    have := List.getElem_mem h2
    rw [List.getElem_drop] at this
    convert this using 2; omega
  have := key _ hi hle
  rwa [List.getElem_idxOf] at this

omit [Fintype V] [DecidableRel G.Adj] in
lemma head_drop_idx {l : List V} {x : V} (hx : x ∈ l) : (l.drop (l.idxOf x)).head? = some x := by
  have hi : l.idxOf x < l.length := List.idxOf_lt_length_iff.2 hx
  rw [List.head?_drop, List.getElem?_eq_getElem hi, List.getElem_idxOf]

/-- **Two-point bound**: `Pr(v, w ∈ P) ≤ h(v) G(v,w) + h(w) G(w,v)`. -/
theorem two_point (hd : 1 ≤ d) (hdeg : ∀ x, G.degree x ≤ d + 1) (a v w : V) (hvw : v ≠ w) :
    ∑ l ∈ liveSet G a, disp G d l * (if v ∈ l ∧ w ∈ l then (1 : ℝ) else 0) ≤
      visit G d a v * greenFn G d v w + visit G d a w * greenFn G d w v := by
  classical
  have h1 := disp_pair_eq (G := G) (d := d) a v w
  have h2 := disp_pair_eq (G := G) (d := d) a w v
  have hp1 := prefix_pair_le (G := G) hd a v w hvw
  have hp2 := prefix_pair_le (G := G) hd a w v (Ne.symm hvw)
  have hpt : ∀ l ∈ liveSet G a, disp G d l * (if v ∈ l ∧ w ∈ l then (1 : ℝ) else 0) ≤
      disp G d l * (if ∃ τ, τ <:+ l ∧ τ.head? = some w ∧ v ∈ τ then (1 : ℝ) else 0) +
      disp G d l * (if ∃ τ, τ <:+ l ∧ τ.head? = some v ∧ w ∈ τ then (1 : ℝ) else 0) := by
    intro l hl
    have hD := disp_nonneg a hd hdeg hl
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hD
    split_ifs with hvw' hA hB hB <;> try norm_num
    exfalso
    obtain ⟨hv, hw⟩ := hvw'
    rcases le_total (l.idxOf w) (l.idxOf v) with hle | hle
    · exact hA ⟨l.drop (l.idxOf w), List.drop_suffix _ _, head_drop_idx hw, mem_drop_idx hw hv hle⟩
    · exact hB ⟨l.drop (l.idxOf v), List.drop_suffix _ _, head_drop_idx hv, mem_drop_idx hv hw hle⟩
  calc ∑ l ∈ liveSet G a, disp G d l * (if v ∈ l ∧ w ∈ l then (1 : ℝ) else 0)
      ≤ ∑ l ∈ liveSet G a, (disp G d l *
          (if ∃ τ, τ <:+ l ∧ τ.head? = some w ∧ v ∈ τ then (1 : ℝ) else 0) +
          disp G d l * (if ∃ τ, τ <:+ l ∧ τ.head? = some v ∧ w ∈ τ then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum hpt
    _ = _ := by rw [Finset.sum_add_distrib, h1, h2]
    _ ≤ _ := add_le_add hp1 hp2

end Walks
end CritFPTAS

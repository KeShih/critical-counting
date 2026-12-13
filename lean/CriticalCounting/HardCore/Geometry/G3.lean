import CriticalCounting.HardCore.Geometry.Meet
import Mathlib.Tactic.Ring

/-!
# The convolution estimates (G3) (Appendix C.2, "The long-lag test")

Paper, Appendix C.2:

> The following elementary convolution estimates will be used:
> `GG_{≤r}(x, z) ≤ C(r + 1) log(2n) G(x, z)`,  `G_{≤r}(x′, z′) ≤ C G_{≤r+2}(x, z)`
> `(x′ ∈ N[x], z′ ∈ N[z])`.  (G3)
> For the first cut at the first site on the `x`-arm also on the `z`-arm; the prefixes form a
> simple trunk. For each trunk there are at most `r + 1` cuts, located by distance from `z`; the
> two tails cost the bubble. With two length caps of `r` the trunk length is at most `2r`. For the
> second prepend the edge from `x` if possible, otherwise drop the initial piece up to `x` and sum
> its weights by the first-visit probability bound; reverse to handle `z`.

## Main results

* `conv_le`: **first bound of (G3), capped form**: if every row bubble satisfies
  `Σ_w G(u, w)² ≤ β`, then `Σ_w G_{≤a}(x, w) G_{≤b}(w, z) ≤ (b + 1) β G_{≤a+b}(x, z)`.
* `G3_conv`: the paper's form `Σ_w G(x, w) G_{≤r}(w, z) ≤ (r + 1) β G(x, z)`; with the bubble
  of (G1), `β = C log(2n)`.
* `G3_conv_cap`: `Σ_w G_{≤r}(x, w) G_{≤r}(w, z) ≤ (r + 1) β G_{≤2r}(x, z)` ("with two length
  caps of `r` the trunk length is at most `2r`").
* `greenLe_nbr_left`: `G_{≤r}(x′, z) ≤ (d + (d + 1)/d) G_{≤r+1}(x, z)` for `x′ ∈ N[x]`.
* `G3_nbhd`: **second bound of (G3)**: `G_{≤r}(x′, z′) ≤ (d + (d + 1)/d)² G_{≤r+2}(x, z)` for
  `x′ ∈ N[x]`, `z′ ∈ N[z]`.

Constants are explicit: `C = (d + (d + 1)/d)²` in the second bound; the first bound holds with
`β` any bound on the row bubble, `C log(2n)` by (G1). No deviation from the paper.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.HardCore.Geometry

open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- `G_{≤r} = Σ_{j ≤ r} G_j`. -/
abbrev greenLe (G : SimpleGraph V) [DecidableRel G.Adj] (d r : ℕ) (x y : V) : ℝ :=
  greenS G d (range (r + 1)) x y

lemma greenLe_eq_sum_SP (r : ℕ) (x y : V) :
    greenLe G d r x y = ∑ l ∈ SP G,
      if l.length - 1 ≤ r ∧ l.getLast? = some x ∧ l.head? = some y then wt d l else 0 := by
  rw [greenLe, greenS_eq_sum_SP]
  refine sum_congr rfl fun l _ => ?_
  simp only [mem_range, Nat.lt_succ_iff]

lemma greenLe_mono {r s : ℕ} (h : r ≤ s) (x y : V) : greenLe G d r x y ≤ greenLe G d s x y :=
  greenS_mono (range_subset_range.2 (by omega)) x y

lemma greenLe_symm (r : ℕ) (x y : V) : greenLe G d r x y = greenLe G d r y x := greenS_symm _ _ _

/-- For `r ≥ n − 1` the cap is void: `G_{≤r} = G`. -/
lemma greenLe_eq_green {r : ℕ} (hr : Fintype.card V ≤ r + 1) (x y : V) :
    greenLe G d r x y = green G d x y := by
  rw [greenLe_eq_sum_SP, green_eq_sum_SP]
  refine sum_congr rfl fun l hl => ?_
  have := length_lt_of_mem_SP hl
  have h : l.length - 1 ≤ r := by omega
  simp [h]

/-- The product `G_{≤a}(x, w) G_{≤b}(z, w)` as a sum over the source pairs of `meet_le`. -/
lemma greenLe_mul_greenLe (a b : ℕ) (x z w : V) :
    greenLe G d a x w * greenLe G d b z w =
      ∑ PQ ∈ (SP G ×ˢ SP G).filter (srcCond a b x z w), wt d PQ.1 * wt d PQ.2 := by
  rw [greenLe_eq_sum_SP, greenLe_eq_sum_SP, sum_mul_sum, sum_filter, sum_product]
  refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ?_
  rw [ite_zero_mul_ite_zero]
  exact if_congr (by simp only [srcCond]; tauto) rfl rfl

/-- **(G3), first bound, capped form.** If `Σ_w G(u, w)² ≤ β` for every `u`, then
`Σ_w G_{≤a}(x, w) G_{≤b}(w, z) ≤ (b + 1) β G_{≤a+b}(x, z)`. -/
theorem conv_le {β : ℝ} (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) (a b : ℕ) (x z : V) :
    ∑ w, greenLe G d a x w * greenLe G d b w z ≤ (b + 1) * β * greenLe G d (a + b) x z := by
  have hβ0 : 0 ≤ β := by
    obtain ⟨u⟩ : Nonempty V := ⟨x⟩
    exact le_trans (sum_nonneg fun _ _ => sq_nonneg _) (hβ u)
  calc ∑ w, greenLe G d a x w * greenLe G d b w z
      = ∑ w, greenLe G d a x w * greenLe G d b z w := by
        simp_rw [greenLe_symm b _ z]
    _ = ∑ w, ∑ PQ ∈ (SP G ×ˢ SP G).filter (srcCond a b x z w), wt d PQ.1 * wt d PQ.2 := by
        simp_rw [greenLe_mul_greenLe]
    _ ≤ ∑ w, ∑ T ∈ SP G, if T.length - 1 ≤ a + b ∧ T.getLast? = some x ∧ T.head? = some z then
          wt d T * ∑ c ∈ range (b + 1),
            (if c < T.length then green G d (T.getD c x) w ^ 2 else 0) else 0 :=
        sum_le_sum fun w _ => meet_le a b x z w
    _ = ∑ T ∈ SP G, if T.length - 1 ≤ a + b ∧ T.getLast? = some x ∧ T.head? = some z then
          wt d T * ∑ c ∈ range (b + 1),
            (if c < T.length then ∑ w, green G d (T.getD c x) w ^ 2 else 0) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        split_ifs
        · rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun c _ => ?_
          split_ifs <;> simp
        · simp
    _ ≤ ∑ T ∈ SP G, if T.length - 1 ≤ a + b ∧ T.getLast? = some x ∧ T.head? = some z then
          wt d T * ((b + 1) * β) else 0 := by
        refine sum_le_sum fun T _ => ?_
        split_ifs
        · refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg _ _)
          calc ∑ c ∈ range (b + 1),
                (if c < T.length then ∑ w, green G d (T.getD c x) w ^ 2 else 0)
              ≤ ∑ _c ∈ range (b + 1), β := sum_le_sum fun c _ => by
                split_ifs
                · exact hβ _
                · exact hβ0
            _ = (b + 1) * β := by simp
        · exact le_rfl
    _ = (b + 1) * β * greenLe G d (a + b) x z := by
        rw [greenLe_eq_sum_SP, mul_sum]
        refine sum_congr rfl fun T _ => ?_
        split_ifs <;> ring

/-- **(G3), first bound** (paper's form): `Σ_w G(x, w) G_{≤r}(w, z) ≤ (r + 1) β G(x, z)`
when every row bubble is at most `β` (by (G1), `β = C log(2n)`). -/
theorem G3_conv {β : ℝ} (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) (r : ℕ) (x z : V) :
    ∑ w, green G d x w * greenLe G d r w z ≤ (r + 1) * β * green G d x z := by
  set N := Fintype.card V
  have h := conv_le hβ N r x z
  rw [greenLe_eq_green (by omega : N ≤ N + r + 1)] at h
  simp_rw [greenLe_eq_green (G := G) (d := d) (by omega : N ≤ N + 1)] at h
  exact h

/-- **(G3), first bound with two caps**: `Σ_w G_{≤r}(x, w) G_{≤r}(w, z) ≤ (r + 1) β G_{≤2r}(x, z)`. -/
theorem G3_conv_cap {β : ℝ} (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) (r : ℕ) (x z : V) :
    ∑ w, greenLe G d r x w * greenLe G d r w z ≤ (r + 1) * β * greenLe G d (2 * r) x z := by
  have := conv_le hβ r r x z
  rwa [show r + r = 2 * r by ring] at this

/-! ### The neighbourhood comparison -/

/-- **Moving the start to a neighbour**: `G_{≤r}(x′, z) ≤ (d + (d + 1)/d) G_{≤r+1}(x, z)` for
`x′ ∈ N[x]`. Prepend the edge `x x′` if the path avoids `x`; otherwise cut at `x` and pay the
initial piece `x′ ⇝ x` by the first-visit bound `G(x′, x) ≤ (d + 1)/d`. -/
theorem greenLe_nbr_left (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x x' : V}
    (hx : x' = x ∨ G.Adj x x') (r : ℕ) (z : V) :
    greenLe G d r x' z ≤ ((d : ℝ) + ((d : ℝ) + 1) / d) * greenLe G d (r + 1) x z := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : (1 : ℝ) ≤ (d : ℝ) + ((d : ℝ) + 1) / d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 ≤ ((d : ℝ) + 1) / d := by positivity
    linarith
  have h0 : 0 ≤ greenLe G d (r + 1) x z := greenS_nonneg _ _ _
  rcases hx with rfl | hxx'
  · calc greenLe G d r x' z ≤ greenLe G d (r + 1) x' z := greenLe_mono (by omega) _ _
      _ = 1 * greenLe G d (r + 1) x' z := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hK h0
  -- split according to whether the path visits `x`
  rw [greenLe_eq_sum_SP, ← sum_filter, ← sum_filter_add_sum_filter_not _ (fun P => x ∈ P)]
  have hpart1 : ∑ P ∈ ((SP G).filter (fun l => l.length - 1 ≤ r ∧ l.getLast? = some x' ∧
      l.head? = some z)).filter (fun P => ¬ x ∈ P), wt d P ≤ d * greenLe G d (r + 1) x z := by
    rw [greenLe_eq_sum_SP, ← sum_filter, mul_sum]
    refine sum_le_sum_of_injOn' (fun P => P ++ [x]) ?_ ?_ ?_ ?_
    · intro P _ P' _ h
      exact List.append_cancel_right h
    · intro P hP
      simp only [mem_filter] at hP ⊢
      obtain ⟨⟨hSP, hlen, hlast, hhead⟩, hxP⟩ := hP
      obtain ⟨hne, hnd, hc⟩ := mem_SP.1 hSP
      refine ⟨mem_SP.2 ⟨by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton x, fun a ha b hb hab => ?_⟩
        rw [List.mem_singleton] at hb
        exact hxP (by rw [← hb, ← hab]; exact ha)
      · refine hc.append (List.isChain_singleton x) fun a ha b hb => ?_
        rw [hlast, Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, ← hb]; exact hxx'.symm
      · simp; omega
      · simp
      · rw [List.head?_append, hhead]; rfl
    · intro P hP
      simp only [mem_filter] at hP
      have hpos := List.length_pos_of_ne_nil (ne_nil_of_mem_SP hP.1.1)
      simp only [wt, List.length_append, List.length_singleton, Nat.add_sub_cancel]
      rw [show P.length = (P.length - 1) + 1 by omega, pow_succ, mul_inv, Nat.add_sub_cancel,
        ← mul_assoc, mul_comm (d : ℝ), mul_assoc, mul_inv_cancel₀ hd0.ne', mul_one]
    · intro Q _; exact mul_nonneg hd0.le (wt_nonneg _ _)
  have hpart2 : ∑ P ∈ ((SP G).filter (fun l => l.length - 1 ≤ r ∧ l.getLast? = some x' ∧
      l.head? = some z)).filter (fun P => x ∈ P), wt d P ≤
      green G d x' x * greenLe G d r x z := by
    rw [green_eq_sum_SP, greenLe_eq_sum_SP, sum_mul_sum, ← sum_product']
    simp_rw [ite_zero_mul_ite_zero]
    rw [← sum_filter]
    refine sum_le_sum_of_injOn' (fun P => (P.drop (P.idxOf x), P.take (P.idxOf x + 1))) ?_ ?_ ?_ ?_
    · intro P hP P' hP' h
      rw [coe_filter] at hP hP'
      simp only [Set.mem_ofPred_eq, mem_filter] at hP hP'
      simp only [Prod.mk.injEq] at h
      have hm := List.idxOf_lt_length_of_mem hP.2
      have hm' := List.idxOf_lt_length_of_mem hP'.2
      have e1 := (split_spec (d := d) hP.1.1 hm).2.2.2.2.2.2.2.2.2
      have e2 := (split_spec (d := d) hP'.1.1 hm').2.2.2.2.2.2.2.2.2
      have hlen : P.idxOf x = P'.idxOf x := by
        have := congrArg List.length h.2
        simp only [List.length_take] at this
        omega
      rw [← e1, ← e2, h.1, h.2, hlen]
    · intro P hP
      simp only [mem_filter] at hP
      obtain ⟨⟨hSP, hlen, hlast, hhead⟩, hxP⟩ := hP
      have hm := List.idxOf_lt_length_of_mem hxP
      obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -, -⟩ := split_spec (d := d) hSP hm
      rw [mem_filter, mem_product]
      refine ⟨⟨h1, h2⟩, ⟨⟨h3.trans hlast, ?_⟩, by rw [h8]; omega, ?_, h6.trans hhead⟩⟩
      · rw [h4, List.getElem?_eq_getElem hm, List.getElem_idxOf]
      · rw [h5, List.getElem?_eq_getElem hm, List.getElem_idxOf]
    · intro P hP
      simp only [mem_filter] at hP
      exact (split_spec (d := d) hP.1.1 (List.idxOf_lt_length_of_mem hP.2)).2.2.2.2.2.2.2.2.1.le
    · intro pq _; exact mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _)
  have hGx : green G d x' x ≤ ((d : ℝ) + 1) / d := green_le hd hdeg x' x
  have hle : greenLe G d r x z ≤ greenLe G d (r + 1) x z := greenLe_mono (by omega) _ _
  have h1 : green G d x' x * greenLe G d r x z ≤ ((d : ℝ) + 1) / d * greenLe G d (r + 1) x z :=
    mul_le_mul hGx hle (greenS_nonneg _ _ _) (by positivity)
  linarith

/-- **(G3), second bound**: `G_{≤r}(x′, z′) ≤ (d + (d + 1)/d)² G_{≤r+2}(x, z)` for
`x′ ∈ N[x]`, `z′ ∈ N[z]` (move the start, then reverse and move the end). -/
theorem G3_nbhd (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x x' z z' : V}
    (hx : x' = x ∨ G.Adj x x') (hz : z' = z ∨ G.Adj z z') (r : ℕ) :
    greenLe G d r x' z' ≤ ((d : ℝ) + ((d : ℝ) + 1) / d) ^ 2 * greenLe G d (r + 2) x z := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : 0 ≤ (d : ℝ) + ((d : ℝ) + 1) / d := by positivity
  calc greenLe G d r x' z' ≤ ((d : ℝ) + ((d : ℝ) + 1) / d) * greenLe G d (r + 1) x z' :=
        greenLe_nbr_left hd hdeg hx r z'
    _ = ((d : ℝ) + ((d : ℝ) + 1) / d) * greenLe G d (r + 1) z' x := by rw [greenLe_symm]
    _ ≤ ((d : ℝ) + ((d : ℝ) + 1) / d) * (((d : ℝ) + ((d : ℝ) + 1) / d) *
          greenLe G d (r + 1 + 1) z x) :=
        mul_le_mul_of_nonneg_left (greenLe_nbr_left hd hdeg hz (r + 1) x) hK
    _ = _ := by rw [greenLe_symm (r + 1 + 1) z x]; ring

end CriticalCounting.HardCore.Geometry

import CriticalCounting.HardCore.Geometry.Statements
import CriticalCounting.HardCore.Geometry.G2Det
import Mathlib.Analysis.PSeries

/-!
# A long dyadic violation forces distant pairs (Appendix C.2, proof of (G5))

Paper, Appendix C.2, "A common short-window partition":

> If for `r ≥ r0` a dyadic contribution `G_{[r,2r)}(y, N_I) > s`, cut after `r/2` steps and let
> `h_i(w) = G_{[r/2,2r]}(w, N_i)`, `h = Σ_{i∈I} h_i`. Removing `h ≤ c′_d s` costs at most `s/2`.
> Since the squared row norm of `G_{r/2}` is at most `C/r²`, the remaining `Σ h²` is at least
> `c s² r²`. Each `h_i ≤ C/r`, so near-index pairs `|i − j| ≤ b0` use at most half this square on
> the retained sites. The capped convolution bound gives a distant-pair sum in (G4) of at least
> `c s² r / log(2n)`.

## Main result

* `pairI_gt_of_violation`: with `r = 2h`, row bubbles `≤ β`, pointwise (G1) bound
  `G_j ≤ C_pt/(1 + j)²`, if `Σ_{i∈J} G_{[2h,4h)}(y, N_i) > s` and
  `h + 1 ≥ 8(2b0 + 1)(d + 2)(d + 1) C_pt/(s d)`, then the distant-pair sum of `J` at cap `8h = 4r`
  exceeds `γ r`, `γ = s² d / (64 C_pt (d + 1) β)` (the paper's `c s² r / log(2n)` with
  `β = C log(2n)`).

Here `N_i = N[x_i]` and the sums run over an arbitrary index set `J` (in (G5), an interval).
The threshold is `c′_d s = s d / (2(d + 1))`. No deviation from the paper.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Geometry

open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : ℕ)

/-- `G_S(y, N_i) = Σ_{z∈N_i} G_S(y, z)`. -/
def gN (w : List V) (S : Finset ℕ) (y : V) (i : ℕ) : ℝ :=
  ∑ z ∈ nbAt G w i, greenS G d S y z

/-- `|i − j| > b0`. -/
def Far (b0 i j : ℕ) : Prop := b0 < i - j ∨ b0 < j - i

instance (b0 i j : ℕ) : Decidable (Far b0 i j) := by unfold Far; infer_instance

/-- The distant-pair sum of the index set `J` at length cap `R`. -/
def pairI (w : List V) (b0 R : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ i ∈ J, ∑ j ∈ J, if Far b0 i j then
    ∑ u ∈ nbAt G w i, ∑ v ∈ nbAt G w j, greenLe G d R u v else 0

variable {G d}

lemma gN_nonneg (w : List V) (S : Finset ℕ) (y : V) (i : ℕ) : 0 ≤ gN G d w S y i :=
  sum_nonneg fun _ _ => greenS_nonneg _ _ _

lemma pairI_nonneg (w : List V) (b0 R : ℕ) (J : Finset ℕ) : 0 ≤ pairI G d w b0 R J :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => greenS_nonneg _ _ _
    · exact le_rfl

lemma pairSum_eq_pairI (b0 R : ℕ) (w : List V) :
    pairSum G d b0 R w = pairI G d w b0 R (range w.length) := rfl

lemma card_nbAt_le (hdeg : ∀ v, G.degree v ≤ d + 1) (w : List V) (i : ℕ) :
    (nbAt G w i).card ≤ d + 2 := by
  unfold nbAt
  cases w[i]? with
  | none => simp
  | some v =>
    simp only [Option.elim, nbhd]
    refine (card_insert_le _ _).trans ?_
    rw [G.card_neighborFinset_eq_degree]
    have := hdeg v; omega

/-- Cut after `h` steps: `G_{[2h,4h)}(y, z) ≤ Σ_x G_h(y, x) G_{[h,4h]}(x, z)`. -/
lemma greenIco_le_conv (h : ℕ) (y z : V) :
    greenS G d (Ico (2 * h) (4 * h)) y z ≤
      ∑ x, greenJ G d h y x * greenIcc G d h (4 * h) x z := by
  calc greenS G d (Ico (2 * h) (4 * h)) y z
      ≤ ∑ ℓ ∈ Ico (2 * h) (4 * h), ∑ x, greenJ G d h y x * greenJ G d (ℓ - h) x z := by
        refine sum_le_sum fun ℓ hℓ => ?_
        rw [mem_Ico] at hℓ
        have := greenJ_add_le (G := G) (d := d) h (ℓ - h) y z
        rwa [show h + (ℓ - h) = ℓ by omega] at this
    _ = ∑ x, greenJ G d h y x * ∑ ℓ ∈ Ico (2 * h) (4 * h), greenJ G d (ℓ - h) x z := by
        rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ x, greenJ G d h y x * greenIcc G d h (4 * h) x z := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (greenJ_nonneg _ _ _)
        refine sum_le_sum_of_injOn' (fun ℓ => ℓ - h) ?_ ?_ (fun _ _ => le_rfl)
          fun _ _ => greenJ_nonneg _ _ _
        · intro a ha b hb hab
          simp only [coe_Ico, Set.mem_Ico] at ha hb
          simp only at hab; omega
        · intro a ha
          rw [mem_Ico] at ha; rw [mem_Icc]; omega

/-- The squared row norm of `G_h`: `Σ_x G_h(y, x)² ≤ C_pt/(h + 1)² · (d + 1)/d`. -/
lemma sum_greenJ_sq_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {Cpt : ℝ}
    (hpt : ∀ j x y, greenJ G d j x y ≤ Cpt / ((j : ℝ) + 1) ^ 2) (h : ℕ) (y : V) :
    ∑ x, greenJ G d h y x ^ 2 ≤ Cpt / ((h : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) / d) := by
  calc ∑ x, greenJ G d h y x ^ 2 ≤ ∑ x, Cpt / ((h : ℝ) + 1) ^ 2 * greenJ G d h y x :=
        sum_le_sum fun x _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hpt h y x) (greenJ_nonneg _ _ _)
    _ = Cpt / ((h : ℝ) + 1) ^ 2 * ∑ x, greenJ G d h y x := by rw [mul_sum]
    _ ≤ Cpt / ((h : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) / d) := by
        refine mul_le_mul_of_nonneg_left (sum_greenJ_le hd hdeg h y) ?_
        have := (greenJ_nonneg (G := G) (d := d) h y y).trans (hpt h y y)
        exact this

/-- Each `h_i(x) = G_{[h,4h]}(x, N_i) ≤ 2 (d + 2) C_pt/(h + 1)`. -/
lemma hh_le (hdeg : ∀ v, G.degree v ≤ d + 1) {Cpt : ℝ} (hCpt : 0 ≤ Cpt)
    (hpt : ∀ j x y, greenJ G d j x y ≤ Cpt / ((j : ℝ) + 1) ^ 2) (w : List V) (h i : ℕ)
    (x : V) : gN G d w (Icc h (4 * h)) x i ≤ 2 * ((d : ℝ) + 2) * Cpt / ((h : ℝ) + 1) := by
  have hrow : ∀ z, greenS G d (Icc h (4 * h)) x z ≤ 2 * Cpt / ((h : ℝ) + 1) := by
    intro z
    calc greenS G d (Icc h (4 * h)) x z ≤ ∑ ℓ ∈ Icc h (4 * h), Cpt / ((ℓ : ℝ) + 1) ^ 2 :=
          sum_le_sum fun ℓ _ => hpt ℓ x z
      _ = Cpt * ∑ ℓ ∈ Icc h (4 * h), (((ℓ + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [mul_sum]; exact sum_congr rfl fun ℓ _ => by push_cast; ring
      _ ≤ Cpt * ∑ i ∈ Ioo h (4 * h + 2), ((i : ℝ) ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ hCpt
          refine sum_le_sum_of_injOn' (fun ℓ => ℓ + 1) ?_ ?_ (fun _ _ => le_rfl)
            fun _ _ => by positivity
          · intro a _ b _ hab; simp only at hab; omega
          · intro a ha; rw [mem_Icc] at ha; rw [mem_Ioo]; omega
      _ ≤ Cpt * (2 / ((h : ℝ) + 1)) := mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) hCpt
      _ = 2 * Cpt / ((h : ℝ) + 1) := by ring
  calc gN G d w (Icc h (4 * h)) x i ≤ ∑ _z ∈ nbAt G w i, 2 * Cpt / ((h : ℝ) + 1) :=
        sum_le_sum fun z _ => hrow z
    _ = (nbAt G w i).card * (2 * Cpt / ((h : ℝ) + 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) + 2) * (2 * Cpt / ((h : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_nbAt_le hdeg w i
    _ = 2 * ((d : ℝ) + 2) * Cpt / ((h : ℝ) + 1) := by ring

/-- At most `2 b0 + 1` indices are near a given one. -/
lemma card_near_le (b0 i : ℕ) (J : Finset ℕ) : (J.filter (fun j => ¬ Far b0 i j)).card ≤ 2 * b0 + 1 := by
  calc (J.filter (fun j => ¬ Far b0 i j)).card ≤ (Icc (i - b0) (i + b0)).card := by
        refine card_le_card fun j hj => ?_
        rw [mem_filter] at hj
        simp only [Far, not_or, not_lt] at hj
        rw [mem_Icc]; omega
    _ ≤ 2 * b0 + 1 := by rw [Nat.card_Icc]; omega

/-- **A long dyadic violation forces distant pairs.** If
`Σ_{i∈J} G_{[2h,4h)}(y, N_i) > s` and `h + 1 ≥ 8(2b0+1)(d+2)(d+1) C_pt/(s d)`, then
`pairI J (8h) > s² / (8 ρ (4h + 1) β)` with `ρ = C_pt/(h + 1)² · (d + 1)/d`. -/
theorem pairI_gt_of_violation (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {Cpt β : ℝ}
    (hCpt : 0 < Cpt) (hpt : ∀ j x y, greenJ G d j x y ≤ Cpt / ((j : ℝ) + 1) ^ 2)
    (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) (hβ0 : 0 < β) (w : List V) (b0 : ℕ)
    (J : Finset ℕ) (y : V) {s : ℝ} (hs : 0 < s) {h : ℕ}
    (hh : 8 * (2 * (b0 : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 1) * Cpt / (s * d) ≤ (h : ℝ) + 1)
    (hviol : s < ∑ i ∈ J, gN G d w (Ico (2 * h) (4 * h)) y i) :
    s ^ 2 / (8 * (Cpt / ((h : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) / d)) * (4 * (h : ℝ) + 1) * β) <
      pairI G d w b0 (8 * h) J := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hh0 : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  set ρ : ℝ := Cpt / ((h : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) / d) with hρ
  have hρ0 : 0 < ρ := by positivity
  set τ : ℝ := s * d / (2 * ((d : ℝ) + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  set Hm : ℝ := 2 * ((d : ℝ) + 2) * Cpt / ((h : ℝ) + 1) with hHm
  set hh_ : ℕ → V → ℝ := fun i x => gN G d w (Icc h (4 * h)) x i
  set H : V → ℝ := fun x => ∑ i ∈ J, hh_ i x
  have hhh0 : ∀ i x, 0 ≤ hh_ i x := fun i x => gN_nonneg _ _ _ _
  have hH0 : ∀ x, 0 ≤ H x := fun x => sum_nonneg fun i _ => hhh0 i x
  set Wp := univ.filter (fun x => τ < H x)
  -- step 1: cut after `h` steps
  have h1 : ∑ i ∈ J, gN G d w (Ico (2 * h) (4 * h)) y i ≤ ∑ x, greenJ G d h y x * H x := by
    calc ∑ i ∈ J, gN G d w (Ico (2 * h) (4 * h)) y i
        ≤ ∑ i ∈ J, ∑ x, greenJ G d h y x * hh_ i x := by
          refine sum_le_sum fun i _ => ?_
          calc gN G d w (Ico (2 * h) (4 * h)) y i
              ≤ ∑ z ∈ nbAt G w i, ∑ x, greenJ G d h y x * greenIcc G d h (4 * h) x z :=
                sum_le_sum fun z _ => greenIco_le_conv h y z
            _ = ∑ x, greenJ G d h y x * hh_ i x := by
                rw [sum_comm]; simp_rw [← mul_sum]; rfl
      _ = ∑ x, greenJ G d h y x * H x := by rw [sum_comm]; simp_rw [← mul_sum]; rfl
  -- step 2: drop the small values of `H`
  have h2 : ∑ x, greenJ G d h y x * H x ≤ s / 2 + ∑ x ∈ Wp, greenJ G d h y x * H x := by
    rw [← sum_filter_add_sum_filter_not univ (fun x => τ < H x)]
    suffices hsm : ∑ x ∈ univ.filter (fun x => ¬ τ < H x), greenJ G d h y x * H x ≤ s / 2 by
      linarith
    calc ∑ x ∈ univ.filter (fun x => ¬ τ < H x), greenJ G d h y x * H x
        ≤ ∑ x ∈ univ.filter (fun x => ¬ τ < H x), greenJ G d h y x * τ := by
          refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (greenJ_nonneg _ _ _)
          rw [mem_filter] at hx; exact not_lt.1 hx.2
      _ ≤ ∑ x, greenJ G d h y x * τ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
            mul_nonneg (greenJ_nonneg _ _ _) hτ0.le
      _ = τ * ∑ x, greenJ G d h y x := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ τ * (((d : ℝ) + 1) / d) := mul_le_mul_of_nonneg_left (sum_greenJ_le hd hdeg h y) hτ0.le
      _ = s / 2 := by rw [hτ]; field_simp
  -- step 3: Cauchy–Schwarz on the retained sites
  set S2 := ∑ x ∈ Wp, H x ^ 2
  have h3 : ∑ x ∈ Wp, greenJ G d h y x * H x ≤ √ρ * √S2 := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt Wp _ _).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ Wp) fun _ _ _ => sq_nonneg _).trans
      (sum_greenJ_sq_le hd hdeg hpt h y)
  have hS2 : s ^ 2 / (4 * ρ) < S2 := by
    have hlt : s / 2 < √ρ * √S2 := by linarith
    have hS0 : 0 ≤ S2 := sum_nonneg fun _ _ => sq_nonneg _
    have := mul_self_lt_mul_self (by positivity) hlt
    rw [show √ρ * √S2 * (√ρ * √S2) = ρ * S2 by
      rw [show √ρ * √S2 * (√ρ * √S2) = (√ρ * √ρ) * (√S2 * √S2) by ring,
        Real.mul_self_sqrt hρ0.le, Real.mul_self_sqrt hS0]] at this
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  -- step 4: near pairs use at most half of `S2`
  have hnearpt : ∀ x, ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then 0 else hh_ i x * hh_ j x) ≤
      (2 * b0 + 1) * Hm * H x := by
    intro x
    rw [show (2 * (b0 : ℝ) + 1) * Hm * H x = ∑ i ∈ J, hh_ i x * ((2 * b0 + 1) * Hm) by
      rw [show H x = ∑ i ∈ J, hh_ i x from rfl, mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    refine sum_le_sum fun i _ => ?_
    calc ∑ j ∈ J, (if Far b0 i j then 0 else hh_ i x * hh_ j x)
        = hh_ i x * ∑ j ∈ J.filter (fun j => ¬ Far b0 i j), hh_ j x := by
          rw [mul_sum, sum_filter]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
      _ ≤ hh_ i x * ∑ _j ∈ J.filter (fun j => ¬ Far b0 i j), Hm :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
            hh_le hdeg hCpt.le hpt w h j x) (hhh0 i x)
      _ ≤ hh_ i x * ((2 * b0 + 1) * Hm) := by
          refine mul_le_mul_of_nonneg_left ?_ (hhh0 i x)
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_near_le b0 i J
  have hcond : (2 * (b0 : ℝ) + 1) * Hm ≤ τ / 2 := by
    have hh' : 8 * (2 * (b0 : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 1) * Cpt ≤
        ((h : ℝ) + 1) * (s * d) := by
      rw [div_le_iff₀ (by positivity)] at hh; linarith
    have e1 : (2 * (b0 : ℝ) + 1) * Hm =
        (2 * (b0 : ℝ) + 1) * (2 * ((d : ℝ) + 2) * Cpt) / ((h : ℝ) + 1) := by rw [hHm]; ring
    have e2 : τ / 2 = s * d / (4 * ((d : ℝ) + 1)) := by rw [hτ]; field_simp; ring
    rw [e1, e2, div_le_div_iff₀ hh0 (by positivity)]
    nlinarith
  have hsplit : ∀ x, H x ^ 2 = ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then 0 else hh_ i x * hh_ j x) +
      ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then hh_ i x * hh_ j x else 0) := by
    intro x
    rw [sq, show H x = ∑ i ∈ J, hh_ i x from rfl, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hfar : S2 / 2 ≤ ∑ x ∈ Wp, ∑ i ∈ J, ∑ j ∈ J,
      (if Far b0 i j then hh_ i x * hh_ j x else 0) := by
    have hnear : ∑ x ∈ Wp, ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then 0 else hh_ i x * hh_ j x) ≤
        S2 / 2 := by
      calc ∑ x ∈ Wp, ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then 0 else hh_ i x * hh_ j x)
          ≤ ∑ x ∈ Wp, (2 * b0 + 1) * Hm * H x := sum_le_sum fun x _ => hnearpt x
        _ ≤ ∑ x ∈ Wp, (τ / 2) * (H x ^ 2 / τ) := by
            refine sum_le_sum fun x hx => ?_
            rw [mem_filter] at hx
            have hHx : H x ≤ H x ^ 2 / τ := by
              rw [le_div_iff₀ hτ0, sq]
              exact mul_le_mul_of_nonneg_left hx.2.le (hH0 x)
            exact mul_le_mul hcond hHx (hH0 x) (by positivity)
        _ = S2 / 2 := by
            rw [← mul_sum, show ∑ x ∈ Wp, H x ^ 2 / τ = S2 / τ by rw [sum_div]]
            field_simp
    have : S2 = ∑ x ∈ Wp, ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then 0 else hh_ i x * hh_ j x) +
        ∑ x ∈ Wp, ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then hh_ i x * hh_ j x else 0) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => hsplit x
    linarith
  -- step 5: distant pairs via the capped convolution (G3)
  have hconv : ∑ x ∈ Wp, ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then hh_ i x * hh_ j x else 0) ≤
      (4 * h + 1) * β * pairI G d w b0 (8 * h) J := by
    calc ∑ x ∈ Wp, ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then hh_ i x * hh_ j x else 0)
        ≤ ∑ x, ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then hh_ i x * hh_ j x else 0) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ Wp) fun x _ _ =>
            sum_nonneg fun i _ => sum_nonneg fun j _ => by
              split_ifs
              · exact mul_nonneg (hhh0 i x) (hhh0 j x)
              · exact le_rfl
      _ = ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then ∑ x, hh_ i x * hh_ j x else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then
            ∑ u ∈ nbAt G w i, ∑ v ∈ nbAt G w j, (4 * h + 1) * β * greenLe G d (8 * h) u v
            else 0) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          split_ifs
          · calc ∑ x, hh_ i x * hh_ j x
                = ∑ u ∈ nbAt G w i, ∑ v ∈ nbAt G w j,
                    ∑ x, greenIcc G d h (4 * h) x u * greenIcc G d h (4 * h) x v := by
                  simp only [hh_, gN, sum_mul_sum]
                  rw [sum_comm]
                  refine sum_congr rfl fun u _ => ?_
                  rw [sum_comm]
              _ ≤ ∑ u ∈ nbAt G w i, ∑ v ∈ nbAt G w j,
                    ∑ x, greenLe G d (4 * h) u x * greenLe G d (4 * h) x v := by
                  refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun x _ => ?_
                  have hsub : Icc h (4 * h) ⊆ range (4 * h + 1) := by
                    intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
                  refine mul_le_mul ?_ (greenS_mono hsub _ _) (greenS_nonneg _ _ _)
                    (greenS_nonneg _ _ _)
                  rw [greenIcc, greenS_symm]; exact greenS_mono hsub _ _
              _ ≤ ∑ u ∈ nbAt G w i, ∑ v ∈ nbAt G w j, (4 * h + 1) * β * greenLe G d (8 * h) u v := by
                  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
                  have := G3_conv_cap (G := G) (d := d) hβ (4 * h) u v
                  rw [show 2 * (4 * h) = 8 * h by ring] at this
                  push_cast at this ⊢
                  exact this
          · exact le_rfl
      _ = (4 * h + 1) * β * pairI G d w b0 (8 * h) J := by
          rw [pairI, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          split_ifs
          · rw [mul_sum]; exact sum_congr rfl fun u _ => by rw [mul_sum]
          · ring
  -- conclude
  have hpos : 0 < (4 * (h : ℝ) + 1) * β := by positivity
  rw [div_lt_iff₀ (by positivity)]
  have hmain : s ^ 2 / (4 * ρ) < 2 * ((4 * h + 1) * β * pairI G d w b0 (8 * h) J) := by linarith
  rw [div_lt_iff₀ (by positivity)] at hmain
  nlinarith

end CriticalCounting.HardCore.Geometry

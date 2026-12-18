import CriticalCounting.Walks.Prop31.Sec8.SecD

/-!
# Sec8/FirstScalar: (eq:row) for the tilted first factor, scalar part (B3 S8.17 (row))

Lane L8. Paper (§8, proof of Lemma 8.1, "Two factors", tex 666–667):

> For the first factor take `B² = Var_i z_i + Var_i h_i`. Indeed `Var_i a_i(z) ≍ Var_i z_i` by the
> derivative formula and positivity of `F`. For small `θ` use
> `h^{2θ} ≤ 1 + 2θ(h-1) - c_d θ (h-1)²  (0 ≤ h ≤ d)`.
> In the averaged square (eq:split) the cross term costs `Cθ √(Var z Var h)`, absorbed by the
> fixed loss in `Var z` and the order-`θ` loss in `Var h`. … In both cases the remaining bound in
> (eq:row) follows by Taylor expansion at `h = 𝟏` and boundedness away from it.

For a reference tuple `z ∈ Box` put `v = π a(z)` (`center (slope z)`), `s = √rad`,
`K_i = K_i(v) = v_i + s` (`Kf d v i`), and a tilt vector `h` with `E_i h_i = 1`, `0 ≤ h ≤ d`.

* `thetaF d = θ = min(1/4, η c_a κ₀² / (8(2d+2)² d⁴))` (B3 S8.17, fixed);
* `c1F d = min(η c_a/2, θ κ₀²/(4d²))`, `C1F d = (5+2d) + (3 + 2d(4+2d)) d²` (fixed);
* **`first_row1`**: `E_i (h_i^θ K_i)² ≤ 1 - c₁ (Var z + Var h)`;
* **`first_row2`**: `(1 - E_j h_j^θ K_j) + (1 - h_i^θ K_i)² ≤ C₁ (Var z + Var h)`.

Deviations: none in substance. The cross term is absorbed by a pointwise AM–GM with
`ε = κ₀²/(8d²)` (the blueprint's AM–GM on `√(Var h Var z)`), giving the blueprint's `c₍₁₎`
exactly; the explicit `C₁` uses `η ≤ 1`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

variable {d : ℕ}

/-- `θ = min(1/4, η c_a κ₀² / (8 (2d+2)² d⁴))`. -/
def thetaF (d : ℕ) : ℝ :=
  min (1 / 4) (eta d * cA d * kappa0 d ^ 2 / (8 * (2 * (d : ℝ) + 2) ^ 2 * (d : ℝ) ^ 4))

/-- `c₁ = min(η c_a / 2, θ κ₀² / (4 d²))`. -/
def c1F (d : ℕ) : ℝ := min (eta d * cA d / 2) (thetaF d * kappa0 d ^ 2 / (4 * (d : ℝ) ^ 2))

/-- `C₁ = (5 + 2d) + (3 + 2d(4 + 2d)) d²`. -/
def C1F (d : ℕ) : ℝ := (5 + 2 * d) + (3 + 2 * d * (4 + 2 * d)) * (d : ℝ) ^ 2

lemma thetaF_pos (hd : 2 ≤ d) : 0 < thetaF d := by
  unfold thetaF
  have := eta_pos hd; have := cA_pos hd; have := kappa0_pos hd; have := d_pos hd
  exact lt_min (by norm_num) (by positivity)

lemma thetaF_le (d : ℕ) : thetaF d ≤ 1 / 4 := min_le_left _ _

lemma c1F_pos (hd : 2 ≤ d) : 0 < c1F d := by
  unfold c1F
  have := eta_pos hd; have := cA_pos hd; have := kappa0_pos hd; have := d_pos hd
  have := thetaF_pos hd
  exact lt_min (by positivity) (by positivity)

lemma cP_le_one (hd : 2 ≤ d) : cP d ≤ 1 := by
  unfold cP gapDen
  have h1 : 1 ≤ cosh (2 : ℝ) := one_le_cosh _
  have h2 : 1 ≤ cosh (2 : ℝ) ^ 4 := one_le_pow₀ h1
  have h3 : (2 : ℝ) ≤ d := two_le_d hd
  rw [div_le_one (by positivity)]
  nlinarith

lemma eta_le_one (hd : 2 ≤ d) : eta d ≤ 1 := by
  unfold eta
  have h := cP_le_one hd
  have := d_pos hd
  rw [div_le_one (by positivity)]
  nlinarith [two_le_d hd]

lemma cA_le (d : ℕ) : cA d ≤ (d : ℝ) ^ 2 := by
  unfold cA
  have h1 : 1 ≤ cosh (2 : ℝ) ^ 4 := one_le_pow₀ (one_le_cosh _)
  have h2 : tanh (Ymin d) ^ 2 ≤ 1 := tanh_sq_le_one _
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (d : ℝ)]

lemma c1F_le_one (hd : 2 ≤ d) : c1F d ≤ 1 := by
  refine (min_le_left _ _).trans ?_
  have he0 := eta_pos hd
  have hc := cA_le d
  have hcp := cP_le_one hd
  have hd0 := d_pos hd
  have h1 : eta d * cA d ≤ eta d * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hc he0.le
  have h2 : eta d * (d : ℝ) ^ 2 = cP d / 8 := by unfold eta; field_simp
  linarith

lemma one_le_C1F (hd : 2 ≤ d) : 1 ≤ C1F d := by
  unfold C1F; have := d_pos hd
  nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 3 + 2 * d * (4 + 2 * d))
    (sq_nonneg (d : ℝ))) le_rfl]

/-! ### Facts on the first factor at a reference tuple -/

lemma var_center (hd : 2 ≤ d) (a : Fin d → ℝ) : var (center a) = var a := by
  unfold var; rw [slotAvg_center hd]; simp only [sub_zero]; exact ms_center a

lemma secant_self_eq (z : Fin d → ℝ) : secant z z = AngularLoss.slope z := funext (secant_self z)

section facts

variable {z : Fin d → ℝ}

/-- `κ₀ ≤ K_i(π a(z)) ≤ d + 1`. -/
lemma fst_K_bounds (hd : 2 ≤ d) (hz : Box z) (i : Fin d) :
    kappa0 d ≤ Kf d (center (AngularLoss.slope z)) i ∧
      Kf d (center (AngularLoss.slope z)) i ≤ d + 1 := by
  have := Kf_chord_bounds hd hz hz i
  rwa [secant_self_eq] at this

lemma fst_rad_nonneg (hd : 2 ≤ d) (hz : Box z) : 0 ≤ rad d (center (AngularLoss.slope z)) := by
  have := rad_chord_nonneg hd hz hz
  rwa [secant_self_eq] at this

lemma fst_s_sq (hd : 2 ≤ d) (hz : Box z) :
    √(rad d (center (AngularLoss.slope z))) ^ 2 = 1 - (1 + eta d) * var (AngularLoss.slope z) := by
  rw [sq_sqrt (fst_rad_nonneg hd hz), rad_center]

/-- S8.14(d) at a reference tuple: `E_i K_i² = 1 - η Var a(z)`. -/
lemma fst_K_sq_mean (hd : 2 ≤ d) (hz : Box z) :
    slotAvg (fun i => Kf d (center (AngularLoss.slope z)) i ^ 2) =
      1 - eta d * var (AngularLoss.slope z) := by
  rw [Kf_sq_mean hd (slotAvg_center hd _) (fst_rad_nonneg hd hz), ms_center]

lemma fst_v_abs (hd : 2 ≤ d) (hz : Box z) (i : Fin d) :
    |center (AngularLoss.slope z) i| ≤ d := by
  have h0 := fun j => physical_nonneg hd hz j
  have h1 := fun j => slope_le_d hd z j
  have hm0 : 0 ≤ slotAvg (AngularLoss.slope z) :=
    div_nonneg (sum_nonneg fun j _ => h0 j) (Nat.cast_nonneg _)
  have hm1 : slotAvg (AngularLoss.slope z) ≤ d := slotAvg_le_const hd _ h1
  unfold center
  have := h0 i; have := h1 i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `Var_i K_i² ≤ (2d+2)² Var a(z)`. -/
lemma fst_var_K_sq (hd : 2 ≤ d) (hz : Box z) :
    var (fun i => Kf d (center (AngularLoss.slope z)) i ^ 2) ≤
      (2 * (d : ℝ) + 2) ^ 2 * var (AngularLoss.slope z) := by
  have := var_Kf_sq_le hd (fun i => fst_v_abs hd hz i)
  rwa [var_center hd] at this

/-- `v_i² ≤ d Var a(z)`. -/
lemma fst_v_sq (hd : 2 ≤ d) (i : Fin d) :
    center (AngularLoss.slope z) i ^ 2 ≤ d * var (AngularLoss.slope z) := by
  rw [← ms_center]
  unfold slotAvg
  rw [mul_div_cancel₀ _ (d_pos hd).ne']
  exact single_le_sum (f := fun j => center (AngularLoss.slope z) j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

end facts

/-- `(h_i - 1)² ≤ d Var h` for `E h = 1`. -/
lemma dev_sq_le (hd : 2 ≤ d) {h : Fin d → ℝ} (hm : slotAvg h = 1) (i : Fin d) :
    (h i - 1) ^ 2 ≤ d * var h := by
  rw [var_of_mean_one hd hm]
  unfold slotAvg
  rw [mul_div_cancel₀ _ (d_pos hd).ne']
  exact single_le_sum (f := fun j => (h j - 1) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

/-! ### (eq:row), first inequality -/

/-- Four-term linearity of `slotAvg`. -/
lemma slotAvg_lin4 (f g k l : Fin d → ℝ) (α β γ : ℝ) :
    slotAvg (fun i => f i + α * g i + β * k i + γ * l i) =
      slotAvg f + α * slotAvg g + β * slotAvg k + γ * slotAvg l := by
  rw [slotAvg_add (fun i => f i + α * g i + β * k i), slotAvg_add (fun i => f i + α * g i),
    slotAvg_add, slotAvg_mul, slotAvg_mul, slotAvg_mul]

/-- **S8.17 (row), first inequality.** -/
theorem first_row1 (hd : 2 ≤ d) {z : Fin d → ℝ} (hz : Box z) {h : Fin d → ℝ}
    (hm : slotAvg h = 1) (h0 : ∀ i, 0 ≤ h i) (hD : ∀ i, h i ≤ d) :
    (∑ i, (h i ^ thetaF d * Kf d (center (AngularLoss.slope z)) i) ^ 2) / d ≤
      1 - c1F d * (var z + var h) := by
  set θ := thetaF d with hθ
  set K := fun i => Kf d (center (AngularLoss.slope z)) i with hK
  set va := var (AngularLoss.slope z)
  set k0 := kappa0 d
  have hd0 := d_pos hd
  have hk0 : 0 < k0 := kappa0_pos hd
  have hθ0 : 0 < θ := thetaF_pos hd
  have hθ1 : θ ≤ 1 / 4 := thetaF_le d
  set q := 2 * θ
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by linarith
  set c := q * (1 - q) / (2 * (d : ℝ) ^ 2)
  have hc : θ / (2 * (d : ℝ) ^ 2) ≤ c := by
    simp only [c, q]
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  set m := slotAvg fun i => K i ^ 2
  set ε := k0 ^ 2 / (8 * (d : ℝ) ^ 2)
  have hε : 0 < ε := by positivity
  -- pointwise bound
  have hpt : ∀ i, (h i ^ θ * K i) ^ 2 ≤
      K i ^ 2 + (q * m) * (h i - 1) + (q * ε - c * k0 ^ 2) * (h i - 1) ^ 2 +
        (q / (4 * ε)) * (K i ^ 2 - m) ^ 2 := by
    intro i
    have hP := rpow_upper hq0 hq1 (show (1 : ℝ) < d by linarith [two_le_d hd]) (h0 i) (hD i)
    have hKk : k0 ^ 2 ≤ K i ^ 2 :=
      pow_le_pow_left₀ hk0.le (fst_K_bounds hd hz i).1 2
    have hK2 : 0 ≤ K i ^ 2 := sq_nonneg _
    have e1 : (h i ^ θ * K i) ^ 2 = h i ^ q * K i ^ 2 := by rw [mul_pow, rpow_sq (h0 i)]
    have hamgm : (h i - 1) * (K i ^ 2 - m) ≤ ε * (h i - 1) ^ 2 + (K i ^ 2 - m) ^ 2 / (4 * ε) := by
      have h4 : 0 ≤ (2 * ε * (h i - 1) - (K i ^ 2 - m)) ^ 2 / (4 * ε) := by positivity
      have e : (2 * ε * (h i - 1) - (K i ^ 2 - m)) ^ 2 / (4 * ε) =
          ε * (h i - 1) ^ 2 + (K i ^ 2 - m) ^ 2 / (4 * ε) - (h i - 1) * (K i ^ 2 - m) := by
        field_simp; ring
      linarith
    have hc0 : 0 ≤ c := le_trans (by positivity) hc
    have step1 : h i ^ q * K i ^ 2 ≤ (1 + q * (h i - 1) - c * (h i - 1) ^ 2) * K i ^ 2 :=
      mul_le_mul_of_nonneg_right hP hK2
    have step2 : c * (h i - 1) ^ 2 * k0 ^ 2 ≤ c * (h i - 1) ^ 2 * K i ^ 2 :=
      mul_le_mul_of_nonneg_left hKk (mul_nonneg hc0 (sq_nonneg _))
    have step3 := mul_le_mul_of_nonneg_left hamgm hq0.le
    rw [e1]
    have e2 : q / (4 * ε) * (K i ^ 2 - m) ^ 2 = q * ((K i ^ 2 - m) ^ 2 / (4 * ε)) := by ring
    rw [e2]
    nlinarith
  have havg := slotAvg_mono hpt
  rw [slotAvg_lin4] at havg
  have hh1 : slotAvg (fun i => h i - 1) = 0 := by
    rw [slotAvg_sub, slotAvg_const hd, hm]; ring
  rw [hh1, ← var_of_mean_one hd hm] at havg
  have hvK : slotAvg (fun i => (K i ^ 2 - m) ^ 2) = var fun i => K i ^ 2 := rfl
  rw [hvK] at havg
  have hm' : m = 1 - eta d * va := fst_K_sq_mean hd hz
  have hvK2 := fst_var_K_sq hd hz
  have hva1 := var_slope_ge hd hz
  have hva2 := var_slope_le hd z
  have hvh := var_nonneg h
  have hvz := var_nonneg z
  -- coefficients
  have hA : q * ε - c * k0 ^ 2 ≤ -(θ * k0 ^ 2 / (4 * (d : ℝ) ^ 2)) := by
    have : θ / (2 * (d : ℝ) ^ 2) * k0 ^ 2 ≤ c * k0 ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    have e : q * ε = θ * k0 ^ 2 / (4 * (d : ℝ) ^ 2) := by simp only [q, ε]; field_simp; ring
    have e' : θ / (2 * (d : ℝ) ^ 2) * k0 ^ 2 = 2 * (θ * k0 ^ 2 / (4 * (d : ℝ) ^ 2)) := by
      field_simp; ring
    linarith
  have hB : q / (4 * ε) * ((2 * (d : ℝ) + 2) ^ 2 * ((d : ℝ) ^ 2 * var z)) ≤
      eta d * cA d / 2 * var z := by
    have hθ2 : θ ≤ eta d * cA d * k0 ^ 2 / (8 * (2 * (d : ℝ) + 2) ^ 2 * (d : ℝ) ^ 4) :=
      min_le_right _ _
    have e : q / (4 * ε) * ((2 * (d : ℝ) + 2) ^ 2 * ((d : ℝ) ^ 2 * var z)) =
        θ * (4 * (2 * (d : ℝ) + 2) ^ 2 * (d : ℝ) ^ 4 / k0 ^ 2) * var z := by
      simp only [q, ε]; field_simp; ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hvz
    calc θ * (4 * (2 * (d : ℝ) + 2) ^ 2 * (d : ℝ) ^ 4 / k0 ^ 2)
        ≤ eta d * cA d * k0 ^ 2 / (8 * (2 * (d : ℝ) + 2) ^ 2 * (d : ℝ) ^ 4) *
            (4 * (2 * (d : ℝ) + 2) ^ 2 * (d : ℝ) ^ 4 / k0 ^ 2) :=
          mul_le_mul_of_nonneg_right hθ2 (by positivity)
      _ = eta d * cA d / 2 := by field_simp; ring
  have hBq : 0 ≤ q / (4 * ε) := by positivity
  have hvK3 : var (fun i => K i ^ 2) ≤ (2 * (d : ℝ) + 2) ^ 2 * ((d : ℝ) ^ 2 * var z) :=
    hvK2.trans (mul_le_mul_of_nonneg_left hva2 (by positivity))
  have hT1 := mul_le_mul_of_nonneg_left hvK3 hBq
  have hT2 : (q * ε - c * k0 ^ 2) * var h ≤ -(θ * k0 ^ 2 / (4 * (d : ℝ) ^ 2)) * var h :=
    mul_le_mul_of_nonneg_right hA hvh
  have hη := eta_pos hd
  have hT3 : eta d * (cA d * var z) ≤ eta d * va := mul_le_mul_of_nonneg_left hva1 hη.le
  have hc1a : c1F d ≤ eta d * cA d / 2 := min_le_left _ _
  have hc1b : c1F d ≤ θ * k0 ^ 2 / (4 * (d : ℝ) ^ 2) := min_le_right _ _
  have hfin : c1F d * (var z + var h) ≤
      eta d * cA d / 2 * var z + θ * k0 ^ 2 / (4 * (d : ℝ) ^ 2) * var h := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hc1a hvz) (mul_le_mul_of_nonneg_right hc1b hvh)
  change slotAvg (fun i => (h i ^ θ * K i) ^ 2) ≤ _
  nlinarith

/-! ### (eq:row), second inequality -/

/-- Mean part of S8.17 (row-2): `1 - E_j h_j^θ K_j ≤ (9/2) Var h + (5/2) Var a(z)`. -/
lemma first_mean_part (hd : 2 ≤ d) {z : Fin d → ℝ} (hz : Box z) {h : Fin d → ℝ}
    (hm : slotAvg h = 1) (h0 : ∀ i, 0 ≤ h i) :
    1 - (∑ j, h j ^ thetaF d * Kf d (center (AngularLoss.slope z)) j) / d ≤
      9 / 2 * var h + 5 / 2 * var (AngularLoss.slope z) := by
  set θ := thetaF d
  set v := center (AngularLoss.slope z) with hvdef
  set s := √(rad d v) with hsdef
  set va := var (AngularLoss.slope z)
  have hd0 := d_pos hd
  have hθ0 : 0 < θ := thetaF_pos hd
  have hθ1 : θ ≤ 1 / 4 := thetaF_le d
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs1 : s ≤ 1 := sqrt_rad_le_one hd v
  have hss : s ^ 2 = 1 - (1 + eta d) * va := fst_s_sq hd hz
  have hη1 := eta_le_one hd
  have hη0 := eta_pos hd
  have hva0 : 0 ≤ va := var_nonneg _
  have hvh := var_nonneg h
  have hK : ∀ j, Kf d v j = v j + s := fun j => rfl
  have hv0 : slotAvg v = 0 := slotAvg_center hd _
  have hvsq : slotAvg (fun j => v j ^ 2) = va := ms_center _
  have hsplit : (∑ j, h j ^ θ * Kf d v j) / d =
      slotAvg (fun j => (h j ^ θ - 1) * v j) + s * slotAvg (fun j => h j ^ θ) := by
    have e : (fun j => h j ^ θ * Kf d v j) =
        fun j => ((h j ^ θ - 1) * v j + v j) + s * h j ^ θ := by
      funext j; rw [hK]; ring
    change slotAvg (fun j => h j ^ θ * Kf d v j) = _
    rw [e, slotAvg_add, slotAvg_add, slotAvg_mul, hv0]; ring
  have hcross : -(var h + va) / 2 ≤ slotAvg (fun j => (h j ^ θ - 1) * v j) := by
    have hpt : ∀ j, -((h j - 1) ^ 2 + v j ^ 2) / 2 ≤ (h j ^ θ - 1) * v j := by
      intro j
      have hr := abs_rpow_sub_one_le hθ0.le (by linarith) (h0 j)
      have h1 : |(h j ^ θ - 1) * v j| ≤ |h j - 1| * |v j| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      have h2 : |h j - 1| * |v j| ≤ ((h j - 1) ^ 2 + v j ^ 2) / 2 := by
        nlinarith [sq_nonneg (|h j - 1| - |v j|), sq_abs (h j - 1), sq_abs (v j)]
      have h3 := neg_abs_le ((h j ^ θ - 1) * v j)
      linarith
    have := slotAvg_mono hpt
    have e : slotAvg (fun j => -((h j - 1) ^ 2 + v j ^ 2) / 2) = -(var h + va) / 2 := by
      have e' : (fun j => -((h j - 1) ^ 2 + v j ^ 2) / 2) =
          fun j => (-1 / 2) * ((h j - 1) ^ 2 + v j ^ 2) := by funext j; ring
      rw [e', slotAvg_mul, slotAvg_add, ← var_of_mean_one hd hm, hvsq]; ring
    linarith
  have hlow := mean_rpow_lower hd hθ0 (by linarith) hm h0
  rw [hsplit]
  rcases le_or_gt (4 * var h) 1 with h4 | h4
  · have hA : s * (1 - 4 * var h) ≤ s * slotAvg (fun j => h j ^ θ) :=
      mul_le_mul_of_nonneg_left hlow hs0
    have hB : s ^ 2 * (1 - 4 * var h) ≤ s * (1 - 4 * var h) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    rw [hss] at hB
    have hC : 0 ≤ (1 + eta d) * va * (4 * var h) :=
      mul_nonneg (mul_nonneg (by linarith) hva0) (by linarith)
    have hD : eta d * va ≤ va := by nlinarith
    nlinarith
  · have hnn : 0 ≤ slotAvg (fun j => (h j ^ θ - 1) * v j) + s * slotAvg (fun j => h j ^ θ) := by
      rw [← hsplit]
      exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (h0 j) _)
        (le_trans (kappa0_pos hd).le (fst_K_bounds hd hz j).1)) hd0.le
    nlinarith

/-- Pointwise part of S8.17 (row-2): `(1 - h_i^θ K_i)² ≤ 2d Var h + 2d(4+2d) Var a(z)`. -/
lemma first_point_part (hd : 2 ≤ d) {z : Fin d → ℝ} (hz : Box z) {h : Fin d → ℝ}
    (hm : slotAvg h = 1) (h0 : ∀ i, 0 ≤ h i) (hD : ∀ i, h i ≤ d) (i : Fin d) :
    (1 - h i ^ thetaF d * Kf d (center (AngularLoss.slope z)) i) ^ 2 ≤
      2 * d * var h + 2 * d * (4 + 2 * d) * var (AngularLoss.slope z) := by
  set θ := thetaF d
  set v := center (AngularLoss.slope z) with hvdef
  set s := √(rad d v) with hsdef
  set va := var (AngularLoss.slope z)
  have hd0 := d_pos hd
  have hd1 : (1 : ℝ) ≤ d := by linarith [two_le_d hd]
  have hθ0 : 0 < θ := thetaF_pos hd
  have hθ1 : θ ≤ 1 / 4 := thetaF_le d
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs1 : s ≤ 1 := sqrt_rad_le_one hd v
  have hss : s ^ 2 = 1 - (1 + eta d) * va := fst_s_sq hd hz
  have hη1 := eta_le_one hd
  have hva0 : 0 ≤ va := var_nonneg _
  have hK : ∀ j, Kf d v j = v j + s := fun j => rfl
  have hr := abs_rpow_sub_one_le hθ0.le (by linarith) (h0 i)
  have h1 : (1 - h i ^ θ) ^ 2 ≤ (h i - 1) ^ 2 := by
    rw [← sq_abs, ← sq_abs (h i - 1), abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h2 := dev_sq_le hd hm i
  have hθd : (h i ^ θ) ^ 2 ≤ d := by
    rw [rpow_sq (h0 i)]; exact rpow_le_d hd1 (h0 i) (hD i) (by linarith) (by linarith)
  have hvi : v i ^ 2 ≤ d * va := fst_v_sq hd i
  have h1s : (1 - s) ^ 2 ≤ (1 + eta d) * va := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have hK1 : (1 - Kf d v i) ^ 2 ≤ (4 + 2 * d) * va := by
    rw [hK]
    have : (1 - (v i + s)) ^ 2 ≤ 2 * (1 - s) ^ 2 + 2 * v i ^ 2 := by
      nlinarith [sq_nonneg ((1 - s) + v i)]
    nlinarith [mul_le_mul_of_nonneg_right hη1 hva0]
  have e : 1 - h i ^ θ * Kf d v i = (1 - h i ^ θ) + h i ^ θ * (1 - Kf d v i) := by ring
  rw [e]
  have h3 : (h i ^ θ * (1 - Kf d v i)) ^ 2 ≤ d * ((4 + 2 * d) * va) := by
    rw [mul_pow]; exact mul_le_mul hθd hK1 (sq_nonneg _) hd0.le
  have h4 : ((1 - h i ^ θ) + h i ^ θ * (1 - Kf d v i)) ^ 2 ≤
      2 * (1 - h i ^ θ) ^ 2 + 2 * (h i ^ θ * (1 - Kf d v i)) ^ 2 := by
    nlinarith [sq_nonneg ((1 - h i ^ θ) - h i ^ θ * (1 - Kf d v i))]
  nlinarith

/-- **S8.17 (row), second inequality.** -/
theorem first_row2 (hd : 2 ≤ d) {z : Fin d → ℝ} (hz : Box z) {h : Fin d → ℝ}
    (hm : slotAvg h = 1) (h0 : ∀ i, 0 ≤ h i) (hD : ∀ i, h i ≤ d) (i : Fin d) :
    (1 - (∑ j, h j ^ thetaF d * Kf d (center (AngularLoss.slope z)) j) / d) +
      (1 - h i ^ thetaF d * Kf d (center (AngularLoss.slope z)) i) ^ 2 ≤
      C1F d * (var z + var h) := by
  have hm1 := first_mean_part hd hz hm h0
  have hp1 := first_point_part hd hz hm h0 hD i
  set va := var (AngularLoss.slope z)
  have hd0 := d_pos hd
  have hva2 : va ≤ (d : ℝ) ^ 2 * var z := var_slope_le hd z
  have hvh := var_nonneg h
  have hvz := var_nonneg z
  have hX : (5 / 2 + 2 * d * (4 + 2 * d)) * va ≤
      (3 + 2 * d * (4 + 2 * d)) * (d : ℝ) ^ 2 * var z := by
    have h5 : (5 / 2 + 2 * d * (4 + 2 * d)) * va ≤
        (5 / 2 + 2 * d * (4 + 2 * d)) * ((d : ℝ) ^ 2 * var z) :=
      mul_le_mul_of_nonneg_left hva2 (by positivity)
    have h6 : 0 ≤ (d : ℝ) ^ 2 * var z := mul_nonneg (sq_nonneg _) hvz
    nlinarith
  have hY : (3 + 2 * d * (4 + 2 * d)) * (d : ℝ) ^ 2 * var z + (9 / 2 + 2 * d) * var h ≤
      C1F d * (var z + var h) := by
    unfold C1F
    have h7 : 0 ≤ (5 + 2 * (d : ℝ)) * var z := mul_nonneg (by positivity) hvz
    have h8 : 0 ≤ (3 + 2 * d * (4 + 2 * d)) * (d : ℝ) ^ 2 * var h :=
      mul_nonneg (by positivity) hvh
    nlinarith
  linarith

end CriticalCounting.Walks.Prop31.Sec8

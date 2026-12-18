import CriticalCounting.Walks.Prop31.Sec8.Scalar

/-!
# Sec8/Factors: the two factors, scalar part (B3 S8.14)

Lane L8. Paper (§8, proof of Lemma 8.1, "Two factors", tex 646–656):

> We separate the first-order variation between slots from the common loss. For a centered
> vector `v` set `K_i(v) = v_i + √(1-(1+η)E_i v_i²)`, `v = π b`, where `η > 0` is a sufficiently
> small fixed constant. Since `E_i v_i² ≲ B_0²`, the radicand exceeds `b̄²` by at least `c B_0²`.
> Thus `K_i(v) = b_i + Θ(B_0²)`, uniformly positive by compactness and the value one at
> neutrality. In particular
> `E_i K_i(v)² = 1 - η E_i v_i²,  0 ≤ b_i/K_i(v) ≤ 1 - c B_0²,  1 - b_i/K_i(v) ≲ B_0²`. (eq:split)

Main statements (`b = secant y y'`, `v = center b`, `y, y' ∈ Box`):
* `eta d = c'/(8d²)`, `rad d v = 1 - (1+η) E_i v_i²`, `Kf d v i = v_i + √(rad d v)`;
* `Kf_sq_mean` (S8.14(d)): `E_i K_i(v)² = 1 - η E_i v_i²` for centered `v` with `rad ≥ 0`;
* `rad_chord` (S8.14(a)): `rad ≥ b̄² + (c'/2) B_0²` and `rad ≥ r0`;
* `Kf_chord_sub` (S8.14(b)): `K_i - b_i = √rad - b̄ ∈ [c'/4 B_0², C_1 B_0²]`;
* `Kf_chord_bounds` (S8.14(c)): `κ_0 ≤ K_i ≤ d+1`, explicit `κ_0`;
* `ratio_chord_bounds` (S8.14(e)): `0 ≤ b_i/K_i ≤ 1 - c_Q B_0²`, `1 - b_i/K_i ≤ C_Q B_0²`;
* S8.14(f) is `secant_self` (Scalar) — the first factor at a single tuple is the chord case
  `y = y' = z`;
* `var_Kf_sq_le`: `Var_i K_i(v)² ≤ (2d+2)² Var_i v` when `|v_i| ≤ d`, `0 ≤ √rad ≤ 1` (used in S8.17).

Deviation: S8.14(g) (holomorphic extension to complex tubes) is not formalized here; it is part of
the analytic interface (see STATUS.md, hypothesis `AOFirst`/`AOSecond`).
-/

noncomputable section

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

variable {d : ℕ}

/-- `η = c'/(8d²)`. -/
def eta (d : ℕ) : ℝ := cP d / (8 * (d : ℝ) ^ 2)

/-- The radicand `1 - (1+η) E_i v_i²`. -/
def rad (d : ℕ) (v : Fin d → ℝ) : ℝ := 1 - (1 + eta d) * slotAvg (fun i => v i ^ 2)

/-- The first-factor formula `K_i(v) = v_i + √(1-(1+η)E_i v_i²)`. -/
def Kf (d : ℕ) (v : Fin d → ℝ) (i : Fin d) : ℝ := v i + √(rad d v)

lemma eta_pos (hd : 2 ≤ d) : 0 < eta d := by
  unfold eta; have := cP_pos hd; have := d_pos hd; positivity

lemma rad_le_one (hd : 2 ≤ d) (v : Fin d → ℝ) : rad d v ≤ 1 := by
  unfold rad
  have := slotAvg_sq_nonneg v
  have := eta_pos hd
  nlinarith

/-- S8.14(d): `E_i K_i(v)² = 1 - η E_i v_i²` for centered `v` with nonnegative radicand. -/
theorem Kf_sq_mean (hd : 2 ≤ d) {v : Fin d → ℝ} (hv : slotAvg v = 0) (hr : 0 ≤ rad d v) :
    slotAvg (fun i => Kf d v i ^ 2) = 1 - eta d * slotAvg (fun i => v i ^ 2) := by
  have e : (fun i => Kf d v i ^ 2) =
      fun i => (v i ^ 2 + (2 * √(rad d v)) * v i) + √(rad d v) ^ 2 := by
    funext i; unfold Kf; ring
  rw [e, slotAvg_add, slotAvg_add, slotAvg_mul, hv, slotAvg_const hd, sq_sqrt hr]
  unfold rad; ring

/-! ### The chord case -/

section chord

variable {y y' : Fin d → ℝ}

/-- Notation: `b̄`. -/
local notation "bb" => slotAvg (secant y y')

lemma var_secant_le (hd : 2 ≤ d) : var (secant y y') ≤ 4 * (d : ℝ) ^ 2 * B0sq y y' :=
  (var_le_ms_sub hd _ 1).trans (secant_dev_le hd y y')

lemma eta_var_secant_le (hd : 2 ≤ d) :
    eta d * var (secant y y') ≤ cP d / 2 * B0sq y y' := by
  have h := mul_le_mul_of_nonneg_left (var_secant_le (y := y) (y' := y') hd) (eta_pos hd).le
  have hd0 := d_pos hd
  calc eta d * var (secant y y') ≤ eta d * (4 * (d : ℝ) ^ 2 * B0sq y y') := h
    _ = _ := by unfold eta; field_simp; ring

lemma rad_center (v : Fin d → ℝ) : rad d (center v) = 1 - (1 + eta d) * var v := by
  unfold rad; rw [ms_center]

/-- S8.14(a), first part: `rad ≥ b̄² + (c'/2) B_0²`. -/
theorem rad_chord_ge (hd : 2 ≤ d) (hy : Box y) (hy' : Box y') :
    bb ^ 2 + cP d / 2 * B0sq y y' ≤ rad d (center (secant y y')) := by
  rw [rad_center]
  have h1 := secant_ms_le hd hy hy'
  have h2 := var_eq_ms_sub_sq hd (secant y y')
  have h3 := eta_var_secant_le (y := y) (y' := y') hd
  nlinarith

/-- `r_0 = min(c'/(8 C_1), 9/16)`. -/
def r0 (d : ℕ) : ℝ := min (cP d / (8 * C1 d)) (9 / 16)

lemma r0_pos (hd : 2 ≤ d) : 0 < r0 d := by
  unfold r0; have := cP_pos hd; have := C1_pos hd
  exact lt_min (by positivity) (by norm_num)

/-- S8.14(a), second part: `rad ≥ r_0`. -/
theorem rad_chord_ge_r0 (hd : 2 ≤ d) (hy : Box y) (hy' : Box y') :
    r0 d ≤ rad d (center (secant y y')) := by
  have h := rad_chord_ge hd hy hy'
  have hC := C1_pos hd
  have hc := cP_pos hd
  rcases le_or_gt (1 / (4 * C1 d)) (B0sq y y') with hB | hB
  · have : cP d / (8 * C1 d) ≤ cP d / 2 * B0sq y y' := by
      calc cP d / (8 * C1 d) = cP d / 2 * (1 / (4 * C1 d)) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
    have := sq_nonneg bb
    exact (min_le_left _ _).trans (by nlinarith [B0sq_nonneg y y'])
  · have hm := (mean_secant_bounds hd y y').2
    have hCB : C1 d * B0sq y y' < 1 / 4 := by
      calc C1 d * B0sq y y' < C1 d * (1 / (4 * C1 d)) := mul_lt_mul_of_pos_left hB hC
        _ = 1 / 4 := by field_simp
    have hb : 3 / 4 < bb := by linarith
    have : (9 / 16 : ℝ) < bb ^ 2 := by nlinarith
    have := B0sq_nonneg y y'
    exact (min_le_right _ _).trans (by nlinarith)

lemma rad_chord_nonneg (hd : 2 ≤ d) (hy : Box y) (hy' : Box y') :
    0 ≤ rad d (center (secant y y')) := (r0_pos hd).le.trans (rad_chord_ge_r0 hd hy hy')

/-- `√rad ≥ b̄`. -/
lemma sqrt_rad_ge (hd : 2 ≤ d) (hy : Box y) (hy' : Box y') :
    bb ≤ √(rad d (center (secant y y'))) := by
  have h := rad_chord_ge hd hy hy'
  have hb := slotAvg_secant_nonneg hd hy hy'
  rw [← sqrt_sq hb]
  exact sqrt_le_sqrt (by nlinarith [B0sq_nonneg y y', cP_pos hd])

lemma sqrt_rad_le_one (hd : 2 ≤ d) (v : Fin d → ℝ) : √(rad d v) ≤ 1 := by
  rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (rad_le_one hd v)

/-- `K_i - b_i = √rad - b̄`. -/
lemma Kf_chord_sub_eq (i : Fin d) :
    Kf d (center (secant y y')) i - secant y y' i = √(rad d (center (secant y y'))) - bb := by
  unfold Kf center; ring

/-- S8.14(b): `c'/4 B_0² ≤ √rad - b̄ ≤ C_1 B_0²`. -/
theorem gap_chord_bounds (hd : 2 ≤ d) (hy : Box y) (hy' : Box y') :
    cP d / 4 * B0sq y y' ≤ √(rad d (center (secant y y'))) - bb ∧
      √(rad d (center (secant y y'))) - bb ≤ C1 d * B0sq y y' := by
  set s := √(rad d (center (secant y y'))) with hs
  have hr := rad_chord_nonneg hd hy hy'
  have hss : s ^ 2 = rad d (center (secant y y')) := sq_sqrt hr
  have h1 := rad_chord_ge hd hy hy'
  have h2 := sqrt_rad_ge hd hy hy'
  have h3 := sqrt_rad_le_one hd (center (secant y y'))
  have h4 := slotAvg_secant_nonneg hd hy hy'
  have hm := mean_secant_bounds hd y y'
  constructor
  · rw [← hs] at h2 h3
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 2 - s - bb by linarith)]
  · rw [← hs] at h3; linarith [hm.2]

/-- `κ_0 = min(c_b y_*/2, c' y_*²/(8d))`. -/
def kappa0 (d : ℕ) : ℝ := min (cb d * yStar d / 2) (cP d * yStar d ^ 2 / (8 * d))

lemma kappa0_pos (hd : 2 ≤ d) : 0 < kappa0 d := by
  unfold kappa0
  have := cb_pos hd; have := cP_pos hd; have := yStar_pos hd; have := d_pos hd
  exact lt_min (by positivity) (by positivity)

lemma energy_ge_single (hd : 2 ≤ d) (y : Fin d → ℝ) (i : Fin d) :
    (y i - yStar d) ^ 2 / d ≤ energy y := by
  have h : (y i - yStar d) ^ 2 ≤ (d : ℝ) * energy y := by
    rw [← energy_sum hd y]
    exact single_le_sum (fun j _ => sq_nonneg (y j - yStar d)) (mem_univ i)
  rw [div_le_iff₀ (d_pos hd)]; linarith

/-- S8.14(c): `κ_0 ≤ K_i ≤ d+1`. -/
theorem Kf_chord_bounds (hd : 2 ≤ d) (hy : Box y) (hy' : Box y') (i : Fin d) :
    kappa0 d ≤ Kf d (center (secant y y')) i ∧ Kf d (center (secant y y')) i ≤ d + 1 := by
  have he := Kf_chord_sub_eq (y := y) (y' := y') i
  obtain ⟨g1, g2⟩ := gap_chord_bounds hd hy hy'
  have hb0 := secant_nonneg hd hy hy' i
  have hbd := secant_le_d hd y y' i
  have hs1 := sqrt_rad_le_one hd (center (secant y y'))
  have hbb := slotAvg_secant_nonneg hd hy hy'
  have hcP := cP_pos hd
  constructor
  · rcases le_or_gt (yStar d) (y i + y' i) with hsum | hsum
    · have hl := secant_ge_lin hd hy hy' i
      have hcb := cb_pos hd
      have : cb d * yStar d / 2 ≤ cb d * ((y i + y' i) / 2) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum hcb.le) (by norm_num)
      have hB := B0sq_nonneg y y'
      exact (min_le_left _ _).trans (by nlinarith)
    · have hys := yStar_pos hd
      have hsq : yStar d ^ 2 / 2 ≤ (y i - yStar d) ^ 2 + (y' i - yStar d) ^ 2 := by
        nlinarith [sq_nonneg ((y i - yStar d) - (y' i - yStar d))]
      have hB : yStar d ^ 2 / (2 * d) ≤ B0sq y y' := by
        have a := energy_ge_single hd y i
        have b := energy_ge_single hd y' i
        unfold B0sq
        calc yStar d ^ 2 / (2 * d) = (yStar d ^ 2 / 2) / d := by ring
          _ ≤ ((y i - yStar d) ^ 2 + (y' i - yStar d) ^ 2) / d :=
            div_le_div_of_nonneg_right hsq (d_pos hd).le
          _ = (y i - yStar d) ^ 2 / d + (y' i - yStar d) ^ 2 / d := by ring
          _ ≤ _ := add_le_add a b
      have : cP d * yStar d ^ 2 / (8 * d) ≤ cP d / 4 * B0sq y y' := by
        calc cP d * yStar d ^ 2 / (8 * d) = cP d / 4 * (yStar d ^ 2 / (2 * d)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
      exact (min_le_right _ _).trans (by linarith)
  · linarith

/-- `c_Q = c'/(4(d+1))`, `C_Q = C_1/κ_0`. -/
def cQ (d : ℕ) : ℝ := cP d / (4 * ((d : ℝ) + 1))
def CQ (d : ℕ) : ℝ := C1 d / kappa0 d

lemma cQ_pos (hd : 2 ≤ d) : 0 < cQ d := by
  unfold cQ; have := cP_pos hd; have := d_pos hd; positivity

lemma CQ_pos (hd : 2 ≤ d) : 0 < CQ d := by
  unfold CQ; have := C1_pos hd; have := kappa0_pos hd; positivity

/-- S8.14(e). -/
theorem ratio_chord_bounds (hd : 2 ≤ d) (hy : Box y) (hy' : Box y') (i : Fin d) :
    0 ≤ secant y y' i / Kf d (center (secant y y')) i ∧
      secant y y' i / Kf d (center (secant y y')) i ≤ 1 - cQ d * B0sq y y' ∧
      1 - secant y y' i / Kf d (center (secant y y')) i ≤ CQ d * B0sq y y' := by
  set K := Kf d (center (secant y y')) i
  have he := Kf_chord_sub_eq (y := y) (y' := y') i
  obtain ⟨g1, g2⟩ := gap_chord_bounds hd hy hy'
  obtain ⟨k1, k2⟩ := Kf_chord_bounds hd hy hy' i
  have hk0 := kappa0_pos hd
  have hK : 0 < K := lt_of_lt_of_le hk0 k1
  have hb0 := secant_nonneg hd hy hy' i
  have hB := B0sq_nonneg y y'
  have hrat : 1 - secant y y' i / K = (√(rad d (center (secant y y'))) - bb) / K := by
    field_simp; linarith
  refine ⟨div_nonneg hb0 hK.le, ?_, ?_⟩
  · have : cQ d * B0sq y y' ≤ (√(rad d (center (secant y y'))) - bb) / K := by
      rw [le_div_iff₀ hK]
      unfold cQ
      have hd1 : (0 : ℝ) < d + 1 := by have := d_pos hd; linarith
      calc cP d / (4 * ((d : ℝ) + 1)) * B0sq y y' * K
          ≤ cP d / (4 * ((d : ℝ) + 1)) * B0sq y y' * (d + 1) :=
            mul_le_mul_of_nonneg_left k2 (by have := cP_pos hd; positivity)
        _ = cP d / 4 * B0sq y y' := by field_simp
        _ ≤ _ := g1
    linarith
  · rw [hrat, div_le_iff₀ hK]
    unfold CQ
    calc √(rad d (center (secant y y'))) - bb ≤ C1 d * B0sq y y' := g2
      _ = C1 d / kappa0 d * B0sq y y' * kappa0 d := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left k1 (by have := C1_pos hd; positivity)

end chord

/-- `Var_i K_i(v)² ≤ (2d+2)² Var_i v` for `|v_i| ≤ d` and `0 ≤ √rad ≤ 1`. -/
theorem var_Kf_sq_le (hd : 2 ≤ d) {v : Fin d → ℝ} (hv : ∀ i, |v i| ≤ d) :
    var (fun i => Kf d v i ^ 2) ≤ (2 * (d : ℝ) + 2) ^ 2 * var v := by
  apply var_mono_pairs hd
  intro i j
  set s := √(rad d v)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs1 : s ≤ 1 := sqrt_rad_le_one hd v
  have e : Kf d v i ^ 2 - Kf d v j ^ 2 = (v i - v j) * (v i + v j + 2 * s) := by
    unfold Kf; ring
  rw [e, mul_pow, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hi := abs_le.mp (hv i)
  have hj := abs_le.mp (hv j)
  have : |v i + v j + 2 * s| ≤ 2 * d + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

end CriticalCounting.Walks.Prop31.Sec8

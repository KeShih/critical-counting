import CriticalCounting.Walks.Prop31.Moment.CalibH
import CriticalCounting.Walks.Prop31.Sec8.Scalar

/-!
# Moment/CalibL: the log-corrections `l_i` and the chord slopes (B4.1.3, B4.0.4)

Lane L10 of the Prop 3.1 campaign. Paper (`critical-counting-walks.tex`, §9.1, tex 717–722):

> For a live parent, `|X| ≤ |X̄_child| + C V_X` by nonexpansion on constant tuples and symmetric
> Taylor expansion about the child means. … Thus `l_i = h(X) − h(X_i)` has mean at most
> `C κ_0 V_X`, improved to `(C − cb) κ_0 V_X` in (eq:highmoment), and `|l_i| ≲ κ_0 min(B, bB²)`.

Objects (hard-core map `F = angF (lamC d)`, neutral angle `y_* = yStar d`, chord slopes
`b_i = RealPair.secant y y' i` of L8/old library, box `Box = [0,2]^d`):
* child offsets `X_i = (y_i − y_*, y'_i − y_*)`, live parent offset `X = (F(y) − y_*, F(y') − y_*)`;
* `lcorr κ_0 b y y' i = h(X) − h(X_i)`; `B_0² = B0sq y y' = E_i|X_i|²` (L8).

Main statements (`y, y' ∈ Box`, `κ_0 ≥ 0`, `b > 0`):
* `lcorr_sq_le`: `l_i² ≤ Cl2 κ_0² B_0²`, `Cl2 = 4(32d² + d + 2)` (B4.1.3(c), first form);
* `abs_lcorr_le`: `|l_i| ≤ κ_0 b (32d² + d + 2) B_0²/2` (B4.1.3(c), second form);
* `lcorr_mean_le`: `E_i l_i ≤ 2d κ_0 B_0²` (B4.1.3(a));
* `lcorr_mean_le_strong`: if all `|X_i| ≤ 1/b`, `E_i l_i ≤ 2d κ_0 B_0² − (κ_0 b/6) V_X` (B4.1.3(b));
* `lcorr_sub_le`: `|l_i − l_k| ≤ κ_0 |X_i − X_k|` (B4.1.3(d));
* `secant_sub_le`: `|b_i − b_k| ≤ d |X_i − X_k|` (smoothness of the slopes, used in B4.1.5).

Deviation (no weakening of the consequences): instead of B4.0.4 (`|X| ≤ |X̄| + C V_X`) we use the
old library's `Warm.reflected_offset` (`|F(y) − y_* + E_i(y_i − y_*)| ≤ 2d·energy(y)`), i.e.
`|X + X̄| ≤ 2d B_0²` with `h` even; this gives `E l_i ≤ 2dκ_0 B_0²` in place of `Cκ_0 V_X`. The
extra `|X̄|²` part is absorbed by the gap `−c'B_0²` once `κ_0 ≤ c'/(8d)` (see `Calib.lean`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Moment

variable {d : ℕ}

/-- The log-correction `l_i = h(X^{live}) − h(X_i)`. -/
def lcorr (d : ℕ) (κ0 b : ℝ) (y y' : Fin d → ℝ) (i : Fin d) : ℝ :=
  calibH κ0 b (angF (lamC d) y - yStar d) (angF (lamC d) y' - yStar d) -
    calibH κ0 b (y i - yStar d) (y' i - yStar d)

/-- `Cl2 = 4(32d² + d + 2)`. -/
def Cl2 (d : ℕ) : ℝ := 4 * (32 * (d : ℝ) ^ 2 + d + 2)

lemma Cl2_ge_one : 1 ≤ Cl2 d := by
  unfold Cl2; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith

lemma energy_eq (y : Fin d → ℝ) : energy y = (∑ i, (y i - yStar d) ^ 2) / d := rfl

lemma B0sq_eq (y y' : Fin d → ℝ) :
    Sec8.B0sq y y' = (∑ i, ((y i - yStar d) ^ 2 + (y' i - yStar d) ^ 2)) / d := by
  unfold Sec8.B0sq; rw [energy_eq, energy_eq, sum_add_distrib, add_div]

lemma sq_le_d_energy [NeZero d] (y : Fin d → ℝ) (i : Fin d) :
    (y i - yStar d) ^ 2 ≤ d * energy y := by
  have hd := d_pos (d := d)
  rw [energy_eq, mul_div_cancel₀ _ hd.ne']
  exact single_le_sum (f := fun k => (y k - yStar d) ^ 2) (fun k _ => sq_nonneg _) (mem_univ i)

lemma mean_sq_le_energy [NeZero d] (y : Fin d → ℝ) :
    ((∑ i, (y i - yStar d)) / d) ^ 2 ≤ energy y := by
  have h := varU_nonneg (d := d) (fun i => y i - yStar d)
  unfold varU at h; rw [energy_eq]; linarith

/-- The live parent offset is the reflected mean child offset up to `2d·energy`. -/
lemma parent_sq_le [NeZero d] (hd : 2 ≤ d) {y : Fin d → ℝ} (hy : Box y) :
    (angF (lamC d) y - yStar d) ^ 2 ≤ (32 * (d : ℝ) ^ 2 + 2) * energy y := by
  have hr := Warm.reflected_offset hd y
  have he := energy_box hd hy
  have he0 := energy_nonneg y
  have hm := mean_sq_le_energy y
  set m := slotAvg (fun i => y i - yStar d) with hmdef
  have hm' : m ^ 2 ≤ energy y := by rw [hmdef]; exact hm
  have h1 : (angF (lamC d) y - yStar d + m) ^ 2 ≤ (2 * d * energy y) ^ 2 :=
    sq_le_sq' (abs_le.mp hr).1 (abs_le.mp hr).2
  have h2 : (2 * (d : ℝ) * energy y) ^ 2 ≤ 16 * (d : ℝ) ^ 2 * energy y := by
    have : energy y * energy y ≤ 4 * energy y := mul_le_mul_of_nonneg_right he he0
    nlinarith
  nlinarith [sq_nonneg (angF (lamC d) y - yStar d + m + m)]

variable [NeZero d] {κ0 b : ℝ}

/-- B4.1.3(c), first form: `l_i² ≤ Cl2 κ_0² B_0²`. -/
theorem lcorr_sq_le (hd : 2 ≤ d) (hκ : 0 ≤ κ0) (hb : 0 < b) {y y' : Fin d → ℝ} (hy : Box y)
    (hy' : Box y') (i : Fin d) : lcorr d κ0 b y y' i ^ 2 ≤ Cl2 d * κ0 ^ 2 * Sec8.B0sq y y' := by
  set FX := angF (lamC d) y - yStar d
  set FY := angF (lamC d) y' - yStar d
  set p := y i - yStar d
  set q := y' i - yStar d
  have hl := calibH_lip (b := b) hκ hb FX FY p q
  have hs := sqrt_sq_add_le (FX - p) (FY - q)
  have h1 : |lcorr d κ0 b y y' i| ≤ κ0 * (|FX| + |FY| + |p| + |q|) := by
    unfold lcorr
    refine hl.trans (mul_le_mul_of_nonneg_left (hs.trans ?_) hκ)
    have := abs_sub (FX) p; have := abs_sub FY q; linarith
  have h2 : lcorr d κ0 b y y' i ^ 2 ≤ (κ0 * (|FX| + |FY| + |p| + |q|)) ^ 2 :=
    sq_le_sq' (by linarith [(abs_le.mp h1).1]) (abs_le.mp h1).2
  have h3 : (|FX| + |FY| + |p| + |q|) ^ 2 ≤ 4 * (FX ^ 2 + FY ^ 2 + p ^ 2 + q ^ 2) := by
    nlinarith [sq_abs FX, sq_abs FY, sq_abs p, sq_abs q, sq_nonneg (|FX| - |FY|),
      sq_nonneg (|FX| - |p|), sq_nonneg (|FX| - |q|), sq_nonneg (|FY| - |p|),
      sq_nonneg (|FY| - |q|), sq_nonneg (|p| - |q|)]
  have hF := parent_sq_le hd hy
  have hF' := parent_sq_le hd hy'
  have hp := sq_le_d_energy y i
  have hq := sq_le_d_energy y' i
  have hsum : FX ^ 2 + FY ^ 2 + p ^ 2 + q ^ 2 ≤ (32 * (d : ℝ) ^ 2 + d + 2) * Sec8.B0sq y y' := by
    unfold Sec8.B0sq; nlinarith [energy_nonneg y, energy_nonneg y']
  rw [mul_pow] at h2
  have hκ2 : 0 ≤ κ0 ^ 2 := sq_nonneg _
  calc lcorr d κ0 b y y' i ^ 2 ≤ κ0 ^ 2 * (4 * (FX ^ 2 + FY ^ 2 + p ^ 2 + q ^ 2)) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 hκ2)
    _ ≤ κ0 ^ 2 * (4 * ((32 * (d : ℝ) ^ 2 + d + 2) * Sec8.B0sq y y')) := by gcongr
    _ = Cl2 d * κ0 ^ 2 * Sec8.B0sq y y' := by unfold Cl2; ring

/-- B4.1.3(c), second form: `|l_i| ≤ κ_0 b (32d² + d + 2) B_0²/2`. -/
theorem abs_lcorr_le (hd : 2 ≤ d) (hκ : 0 ≤ κ0) (hb : 0 < b) {y y' : Fin d → ℝ} (hy : Box y)
    (hy' : Box y') (i : Fin d) :
    |lcorr d κ0 b y y' i| ≤ κ0 * b * (32 * (d : ℝ) ^ 2 + d + 2) * Sec8.B0sq y y' / 2 := by
  set FX := angF (lamC d) y - yStar d
  set FY := angF (lamC d) y' - yStar d
  set p := y i - yStar d
  set q := y' i - yStar d
  have h1 := calibH_nonneg hκ hb FX FY
  have h2 := calibH_nonneg hκ hb p q
  have h3 := calibH_le_quad hκ hb FX FY
  have h4 := calibH_le_quad hκ hb p q
  have hF := parent_sq_le hd hy
  have hF' := parent_sq_le hd hy'
  have hp := sq_le_d_energy y i
  have hq := sq_le_d_energy y' i
  have hsum : FX ^ 2 + FY ^ 2 + p ^ 2 + q ^ 2 ≤ (32 * (d : ℝ) ^ 2 + d + 2) * Sec8.B0sq y y' := by
    unfold Sec8.B0sq; nlinarith [energy_nonneg y, energy_nonneg y']
  have hkb : 0 ≤ κ0 * b := mul_nonneg hκ hb.le
  have h5 := mul_le_mul_of_nonneg_left hsum hkb
  unfold lcorr
  rw [abs_le]; constructor <;> nlinarith

/-- B4.1.3(d): `|l_i − l_k| ≤ κ_0 |X_i − X_k|`. -/
theorem lcorr_sub_le (hκ : 0 ≤ κ0) (hb : 0 < b) (y y' : Fin d → ℝ) (i k : Fin d) :
    |lcorr d κ0 b y y' i - lcorr d κ0 b y y' k| ≤
      κ0 * √((y i - y k) ^ 2 + (y' i - y' k) ^ 2) := by
  have h := calibH_lip (b := b) hκ hb (y k - yStar d) (y' k - yStar d) (y i - yStar d)
    (y' i - yStar d)
  have e : lcorr d κ0 b y y' i - lcorr d κ0 b y y' k =
      calibH κ0 b (y k - yStar d) (y' k - yStar d) - calibH κ0 b (y i - yStar d) (y' i - yStar d) := by
    unfold lcorr; ring
  rw [e]
  have e2 : (y k - yStar d - (y i - yStar d)) ^ 2 + (y' k - yStar d - (y' i - yStar d)) ^ 2 =
      (y i - y k) ^ 2 + (y' i - y' k) ^ 2 := by ring
  rwa [e2] at h

/-- The mean correction is bounded by the parent's reflected offset: `h(X) − h(X̄) ≤ 2dκ_0 B_0²`. -/
lemma parent_minus_mean_le (hd : 2 ≤ d) (hκ : 0 ≤ κ0) (hb : 0 < b) (y y' : Fin d → ℝ) :
    calibH κ0 b (angF (lamC d) y - yStar d) (angF (lamC d) y' - yStar d) -
        calibH κ0 b ((∑ i, (y i - yStar d)) / d) ((∑ i, (y' i - yStar d)) / d) ≤
      2 * d * κ0 * Sec8.B0sq y y' := by
  set mp := (∑ i, (y i - yStar d)) / d
  set mq := (∑ i, (y' i - yStar d)) / d
  rw [← calibH_neg (κ0 := κ0) (b := b) mp mq]
  have hl := calibH_lip (b := b) hκ hb (angF (lamC d) y - yStar d) (angF (lamC d) y' - yStar d)
    (-mp) (-mq)
  have hs := sqrt_sq_add_le (angF (lamC d) y - yStar d - -mp) (angF (lamC d) y' - yStar d - -mq)
  have hr := Warm.reflected_offset hd y
  have hr' := Warm.reflected_offset hd y'
  have e1 : angF (lamC d) y - yStar d - -mp = angF (lamC d) y - yStar d + slotAvg (fun i => y i - yStar d) := by
    rw [sub_neg_eq_add]; rfl
  have e2 : angF (lamC d) y' - yStar d - -mq =
      angF (lamC d) y' - yStar d + slotAvg (fun i => y' i - yStar d) := by
    rw [sub_neg_eq_add]; rfl
  rw [e1, e2] at hs hl
  have h := (le_abs_self _).trans hl
  have h2 := mul_le_mul_of_nonneg_left (hs.trans (add_le_add hr hr')) hκ
  unfold Sec8.B0sq
  nlinarith

/-- B4.1.3(a): `E_i l_i ≤ 2dκ_0 B_0²`. -/
theorem lcorr_mean_le (hd : 2 ≤ d) (hκ : 0 ≤ κ0) (hb : 0 < b) (y y' : Fin d → ℝ) :
    (∑ i, lcorr d κ0 b y y' i) / d ≤ 2 * d * κ0 * Sec8.B0sq y y' := by
  have hJ := calibH_jensen (d := d) hκ hb (fun i => y i - yStar d) (fun i => y' i - yStar d)
  have hP := parent_minus_mean_le hd hκ hb y y'
  have hd0 := d_pos (d := d)
  have e : (∑ i, lcorr d κ0 b y y' i) / d =
      calibH κ0 b (angF (lamC d) y - yStar d) (angF (lamC d) y' - yStar d) -
        (∑ i, calibH κ0 b (y i - yStar d) (y' i - yStar d)) / d := by
    unfold lcorr
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e]; linarith

/-- B4.1.3(b): in the small box `E_i l_i ≤ 2dκ_0 B_0² − (κ_0 b/6) V_X`. -/
theorem lcorr_mean_le_strong (hd : 2 ≤ d) (hκ : 0 ≤ κ0) (hb : 0 < b) (y y' : Fin d → ℝ)
    (hsmall : ∀ i, (y i - yStar d) ^ 2 + (y' i - yStar d) ^ 2 ≤ 1 / b ^ 2) :
    (∑ i, lcorr d κ0 b y y' i) / d ≤ 2 * d * κ0 * Sec8.B0sq y y' -
      κ0 * b / 6 * ((∑ i, ((y i - yStar d - (∑ k, (y k - yStar d)) / d) ^ 2 +
        (y' i - yStar d - (∑ k, (y' k - yStar d)) / d) ^ 2)) / d) := by
  have hS := calibH_strong (d := d) hκ hb (fun i => y i - yStar d) (fun i => y' i - yStar d) hsmall
  have hP := parent_minus_mean_le hd hκ hb y y'
  have hd0 := d_pos (d := d)
  have e : (∑ i, lcorr d κ0 b y y' i) / d =
      calibH κ0 b (angF (lamC d) y - yStar d) (angF (lamC d) y' - yStar d) -
        (∑ i, calibH κ0 b (y i - yStar d) (y' i - yStar d)) / d := by
    unfold lcorr
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e]; linarith

/-- Smoothness of the chord slopes: `|b_i − b_k| ≤ d |X_i − X_k|`. -/
theorem secant_sub_le (hd : 2 ≤ d) (y y' : Fin d → ℝ) (i k : Fin d) :
    |secant y y' i - secant y y' k| ≤ d * √((y i - y k) ^ 2 + (y' i - y' k) ^ 2) := by
  set N := √((y i - y k) ^ 2 + (y' i - y' k) ^ 2) with hN
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hN1 : |y i - y k| ≤ N := by
    rw [hN, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y' i - y' k)])
  have hN2 : |y' i - y' k| ≤ N := by
    rw [hN, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y i - y k)])
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      abs (AngularLoss.slope (move y y' t) i - AngularLoss.slope (move y y' t) k) ≤ d * N := by
    intro t ht
    have e : AngularLoss.slope (move y y' t) i - AngularLoss.slope (move y y' t) k =
        ((d : ℝ) * tanh (angF (lamC d) (move y y' t))) *
          (tanh (move y y' t i) - tanh (move y y' t k)) := by
      unfold AngularLoss.slope; ring
    rw [e, abs_mul]
    have h1 : |(d : ℝ) * tanh (angF (lamC d) (move y y' t))| ≤ d := by
      rw [abs_mul, abs_of_nonneg hd0]
      exact mul_le_of_le_one_right hd0 (abs_tanh_lt_one _).le
    have h2 : |tanh (move y y' t i) - tanh (move y y' t k)| ≤ |move y y' t i - move y y' t k| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (tanh_sq_dist _ _)
    have e2 : move y y' t i - move y y' t k = (1 - t) * (y i - y k) + t * (y' i - y' k) := by
      rw [move_apply, move_apply]; unfold diff; ring
    have h3 : |move y y' t i - move y y' t k| ≤ N := by
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t),
        abs_of_nonneg ht.1]
      nlinarith [ht.1, ht.2]
    exact mul_le_mul h1 (h2.trans h3) (abs_nonneg _) hd0
  have hc := (slope_cont y y' i).sub (slope_cont y y' k)
  have hsub : secant y y' i - secant y y' k =
      av (fun t => AngularLoss.slope (move y y' t) i - AngularLoss.slope (move y y' t) k) := by
    unfold secant; rw [av_sub (slope_cont y y' i) (slope_cont y y' k)]
  have hlo : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      -((d : ℝ) * N) ≤ AngularLoss.slope (move y y' t) i - AngularLoss.slope (move y y' t) k :=
    fun t ht => (abs_le.mp (hpt t ht)).1
  have hhi : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      AngularLoss.slope (move y y' t) i - AngularLoss.slope (move y y' t) k ≤ (d : ℝ) * N :=
    fun t ht => (abs_le.mp (hpt t ht)).2
  have h1 := av_mono (continuous_const (y := -((d : ℝ) * N))) hc hlo
  have h2 := av_mono hc (continuous_const (y := (d : ℝ) * N)) hhi
  rw [av_const] at h1 h2
  rw [hsub, abs_le]
  exact ⟨h1, h2⟩

end CriticalCounting.Walks.Prop31.Moment

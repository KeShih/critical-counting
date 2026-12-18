import CriticalCounting.Walks.Prop31.Moment.HighMoment
import CriticalCounting.Walks.Prop31.Moment.PowerGap
import CriticalCounting.Walks.Prop31.Final.Poly

/-!
# Walks Prop 3.1, lane L18 (Final): the parameters of §9 as functions of `L`

Blueprint B4 §0, "Parameter list of §9 (all choices made once, in this order)":
`P₁ = L² + 8`, `r = 1 + 2/P₁`, `κ₀` a small fixed constant, `b = C₀P₁` (`≍ L²`); plus the
bookkeeping parameters of lane L13's reduction (B4.2.11, B4.2.14): the bin width `η = e^{-L²}` and
the exponents `k, j_c, k_x = ⌈10 L²⌉` of the exceptional raw masses `2^{-k}`.

## Contents
* `P1f`, `rf`, `κf`, `bf`, `ηf`, `kf` and their elementary properties (`four_le_P1f`, `P1f_le`,
  `κf_pos`, `κf_le_kap`, `κf_le`, `one_le_bf`, `hmC0_le_bf`, `bf_PB`, `rf_*`, `A_le`).
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31.Moment

/-- `P₁ = ⌈L²⌉ + 8`. -/
def P1f (L : ℝ) : ℕ := ⌈L ^ 2⌉₊ + 8

/-- The calibration slope `κ₀ = min(κ_d, 1/5)` (L10's range `κ₀ ≤ kap d`, L16's `κ₀ ≤ 1/5`). -/
def κf (d : ℕ) : ℝ := min (kap d) (1 / 5)

/-- The curvature scale `b = max(1, C₀(d, κ₀)) · P₁` (`C₀ = hmC0`, L10). -/
def bf (d : ℕ) (L : ℝ) : ℝ := max 1 (hmC0 d (κf d)) * P1f L

/-- The bin width `η = e^{-L²}`. -/
def ηf (L : ℝ) : ℝ := exp (-(L ^ 2))

/-- The exponents `k = j_c = k_x = ⌈10 L²⌉`. -/
def kf (L : ℝ) : ℕ := ⌈10 * L ^ 2⌉₊

variable {d : ℕ}

lemma four_le_P1f (L : ℝ) : 4 ≤ P1f L := by unfold P1f; omega

lemma P1f_le {L : ℝ} (hL : 1 ≤ L) : (P1f L : ℝ) ≤ 10 * L ^ 2 := by
  unfold P1f
  push_cast
  have h := Nat.ceil_lt_add_one (show 0 ≤ L ^ 2 by positivity)
  nlinarith

lemma le_P1f (L : ℝ) : L ^ 2 ≤ (P1f L : ℝ) := by
  unfold P1f; push_cast
  have := Nat.le_ceil (L ^ 2)
  linarith

lemma κf_pos (hd : 2 ≤ d) : 0 < κf d := lt_min (kap_pos hd) (by norm_num)

lemma κf_le_kap : κf d ≤ kap d := min_le_left _ _

lemma κf_le : κf d ≤ 1 / 5 := min_le_right _ _

lemma one_le_bf (L : ℝ) : 1 ≤ bf d L := by
  unfold bf
  have h1 : (1 : ℝ) ≤ P1f L := by
    have := four_le_P1f L; exact_mod_cast (by omega : 1 ≤ P1f L)
  exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) h1

lemma hmC0_le_bf (L : ℝ) : hmC0 d (κf d) * P1f L ≤ bf d L := by
  unfold bf
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

lemma bf_PB {L : ℝ} (hL : 1 ≤ L) : PB (bf d L) L (max 1 (hmC0 d (κf d)) * 10) 2 := by
  unfold PB bf
  have h0 : (0 : ℝ) ≤ max 1 (hmC0 d (κf d)) := le_trans zero_le_one (le_max_left _ _)
  calc max 1 (hmC0 d (κf d)) * (P1f L : ℝ) ≤ max 1 (hmC0 d (κf d)) * (10 * L ^ 2) :=
        mul_le_mul_of_nonneg_left (P1f_le hL) h0
    _ = _ := by ring

lemma rf_one_le (L : ℝ) : 1 ≤ rP (P1f L) := by
  unfold rP
  have : (0 : ℝ) ≤ 2 / (P1f L : ℝ) := by positivity
  linarith

lemma rf_lt_two (L : ℝ) : rP (P1f L) < 2 := by
  unfold rP
  have h4 : (4 : ℝ) ≤ P1f L := by exact_mod_cast four_le_P1f L
  have : 2 / (P1f L : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- `(2n)^{2 − 2/r} ≤ e⁴` for `r = 1 + 2/P₁` and `2n ≤ e^{L+1}`. -/
lemma A_le {n : ℕ} {L : ℝ} (hL : 1 ≤ L) (hn : (n : ℝ) + 2 ≤ exp L) :
    (2 * (n : ℝ)) ^ (2 - 2 / rP (P1f L)) ≤ exp 4 := by
  have hP : (4 : ℝ) ≤ P1f L := by exact_mod_cast four_le_P1f L
  have hr : 2 - 2 / rP (P1f L) = 4 / ((P1f L : ℝ) + 2) := by
    unfold rP
    field_simp
    ring
  rw [hr]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.cast_zero, mul_zero]
    rw [Real.zero_rpow (by positivity)]
    exact (exp_pos 4).le
  have h2n : 0 < 2 * (n : ℝ) := by positivity
  rw [Real.rpow_def_of_pos h2n]
  apply exp_le_exp.2
  have hlog : log (2 * (n : ℝ)) ≤ L + 1 := by
    have h1 : 2 * (n : ℝ) ≤ exp (L + 1) := by
      rw [exp_add]
      have := add_one_le_exp (1 : ℝ)
      have hn' : (n : ℝ) ≤ exp L := by linarith
      have he := exp_pos L
      nlinarith
    calc log (2 * (n : ℝ)) ≤ log (exp (L + 1)) := log_le_log h2n h1
      _ = L + 1 := log_exp _
  have hP2 : L ^ 2 ≤ (P1f L : ℝ) := le_P1f L
  have hpos : 0 < (P1f L : ℝ) + 2 := by linarith
  rw [mul_div_assoc', div_le_iff₀ hpos]
  have hlog0 : 0 ≤ log (2 * (n : ℝ)) := log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    linarith)
  nlinarith

end CriticalCounting.Walks.Prop31.Final

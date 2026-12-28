import CritFPTAS.ScaleLemma1
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# HYP-M, scale.md (9): Taylor estimates of the multiplier at far rows

Helpers for `taylor_far` (ScaleMain). Notation: `q = (d-1)/d`, the child log vacancies
`y_j = log(z_j/q)`, their mean `m`, deviations `e_j = y_j - m`.

* `tfD d y = d - (d-1)e^y = d(1 - q e^y)` (so `c(y) = log(tfD d y)/4`);
* `tfh d y = y/2 + log(tfD d y)/4` (`= c_+(y)`);
* `tfAlpha d m = f(m) - h(f(m)) + h(m) + (d-1)m/2` with `f = fScal d` the parent log vacancy.

The two scalar expansions are `tfAlpha d m = -(d²-1)m²/8 + O(|m|³)` (`tf_alpha_expand`) and
`h(m+e) - h(m) = ((3-d)/4) e + O(|m||e| + e²)` (`tf_h_expand`).
-/

namespace CritFPTAS

open Finset DeletionTree

variable {d : ℕ}

/-! ## Elementary remainders -/

theorem tf_exp3 {u : ℝ} (hu : |u| ≤ 1) : |Real.exp u - 1 - u - u ^ 2 / 2| ≤ |u| ^ 3 := by
  have h := Real.exp_bound hu (n := 3) (by norm_num)
  have e : ∑ i ∈ Finset.range 3, u ^ i / (i.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    try ring
  rw [e] at h
  have hc : ((Nat.succ 3 : ℕ) : ℝ) / (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℕ)) ≤ 1 := by
    norm_num [Nat.factorial]
  calc |Real.exp u - 1 - u - u ^ 2 / 2| = |Real.exp u - (1 + u + u ^ 2 / 2)| := by ring_nf
    _ ≤ _ := h
    _ ≤ |u| ^ 3 := mul_le_of_le_one_right (by positivity) hc

theorem tf_exp_sub_one {u : ℝ} (hu : |u| ≤ 1) : |Real.exp u - 1| ≤ 2 * |u| := by
  have h := Real.abs_exp_sub_one_sub_id_le hu
  have h2 : u ^ 2 ≤ |u| := by
    rw [← sq_abs]; nlinarith [abs_nonneg u]
  calc |Real.exp u - 1| = |(Real.exp u - 1 - u) + u| := by ring_nf
    _ ≤ |Real.exp u - 1 - u| + |u| := abs_add_le _ _
    _ ≤ 2 * |u| := by linarith

theorem tf_log2 {u : ℝ} (hu : |u| ≤ 1 / 2) : |Real.log (1 + u) - u + u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
  have hu1 : |-u| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hu1 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  have e : (0 : ℝ) + (-u) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + (-u) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ) +
      Real.log (1 + u) = Real.log (1 + u) - u + u ^ 2 / 2 := by
    push_cast; ring
  rw [e] at h
  have hden : 1 / 2 ≤ 1 - |u| := by linarith
  calc |Real.log (1 + u) - u + u ^ 2 / 2| ≤ |u| ^ (2 + 1) / (1 - |u|) := h
    _ ≤ |u| ^ 3 / (1 / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 2 * |u| ^ 3 := by ring

theorem tf_log1 {u : ℝ} (hu : |u| ≤ 1 / 2) : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hu1 : |-u| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hu1 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  have e : (0 : ℝ) + (-u) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + Real.log (1 + u) =
      Real.log (1 + u) - u := by
    push_cast; ring
  rw [e] at h
  have hden : 1 / 2 ≤ 1 - |u| := by linarith
  calc |Real.log (1 + u) - u| ≤ |u| ^ (1 + 1) / (1 - |u|) := h
    _ ≤ |u| ^ 2 / (1 / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 2 * u ^ 2 := by rw [sq_abs]; ring

/-! ## The scalar functions -/

/-- `d - (d-1)e^y = d(1 - q e^y)`. -/
noncomputable def tfD (d : ℕ) (y : ℝ) : ℝ := d - ((d : ℝ) - 1) * Real.exp y

/-- `h(y) = y/2 + log(d(1 - q e^y))/4`, the corrected term `c_+` of a vertex of log vacancy `y`. -/
noncomputable def tfh (d : ℕ) (y : ℝ) : ℝ := y / 2 + Real.log (tfD d y) / 4

/-- `α(m) = f(m) - h(f(m)) + h(m) + (d-1)m/2` (`f = fScal d`). -/
noncomputable def tfAlpha (d : ℕ) (m : ℝ) : ℝ :=
  fScal d m - tfh d (fScal d m) + tfh d m + ((d : ℝ) - 1) * m / 2

theorem tf_exp_fScal (hd : 2 ≤ d) (m : ℝ) :
    Real.exp (fScal d m) = 1 / (qd d + Real.exp (d * m) / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpos : 0 < qd d + Real.exp (d * m) / d := by
    have := qd_pos hd; positivity
  unfold fScal
  rw [Real.exp_neg, Real.exp_log hpos, one_div]

theorem tf_tfD_fScal (hd : 2 ≤ d) (m : ℝ) :
    tfD d (fScal d m) = Real.exp (d * m) * Real.exp (fScal d m) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpos : 0 < qd d + Real.exp (d * m) / d := by
    have := qd_pos hd; positivity
  unfold tfD
  rw [tf_exp_fScal hd]
  have hX : 0 < (d : ℝ) - 1 + Real.exp (d * m) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith [Real.exp_pos (d * m)]
  have e1 : qd d + Real.exp (d * m) / d = ((d : ℝ) - 1 + Real.exp (d * m)) / d := by
    unfold qd; ring
  rw [e1, one_div_div]
  field_simp
  ring

/-- `4α(m) = f(m) + dm + log(D(m))`. -/
theorem tf_alpha_eq (hd : 2 ≤ d) (m : ℝ) (hD : 0 < tfD d m) :
    4 * tfAlpha d m = fScal d m + d * m + Real.log (tfD d m) := by
  have hlog : Real.log (tfD d (fScal d m)) = d * m + fScal d m := by
    rw [tf_tfD_fScal hd, Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_exp]
  unfold tfAlpha tfh
  rw [hlog]
  ring

/-! ### Pure real bounds for the α-expansion (`D` stands for the degree `d`) -/

theorem tfa_a_le {D M m ra : ℝ} (hD : 2 ≤ D) (hM0 : 0 ≤ M) (hDM : D * M ≤ 1 / 4) (hm : |m| = M)
    (hra : |ra| ≤ D ^ 2 * M ^ 3) : |m + D * m ^ 2 / 2 + ra| ≤ 2 * M := by
  have hm2 : m ^ 2 = M ^ 2 := by rw [← hm, sq_abs]
  have e2 : |D * m ^ 2 / 2| = D * M ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ D), abs_of_nonneg (sq_nonneg m),
      hm2]; norm_num
  have t1 := abs_add_le (m + D * m ^ 2 / 2) ra
  have t2 := abs_add_le m (D * m ^ 2 / 2)
  have f1 : D * M ^ 2 ≤ M / 4 := by
    have := mul_le_mul_of_nonneg_right hDM hM0; nlinarith
  have f2 : D ^ 2 * M ^ 3 ≤ M / 16 := by
    have h0 : 0 ≤ D * M := by positivity
    have hsq : (D * M) ^ 2 ≤ 1 / 16 := by nlinarith
    have := mul_le_mul_of_nonneg_right hsq hM0
    nlinarith
  rw [e2, hm] at *
  linarith

theorem tfa_B_le {D M m rb : ℝ} (hD : 2 ≤ D) (hM0 : 0 ≤ M) (hDM : D * M ≤ 1 / 4) (hm : |m| = M)
    (hrb : |rb| ≤ D * M ^ 3) : |-(D - 1) * m - (D - 1) * m ^ 2 / 2 + rb| ≤ 2 * D * M := by
  have hm2 : m ^ 2 = M ^ 2 := by rw [← hm, sq_abs]
  have hM1 : M ≤ 1 := by nlinarith
  have e1 : |-(D - 1) * m| = (D - 1) * M := by
    rw [abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < D - 1), hm]
  have e2 : |(D - 1) * m ^ 2 / 2| = (D - 1) * M ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < D - 1),
      abs_of_nonneg (sq_nonneg m), hm2]; norm_num
  have t1 := abs_add_le (-(D - 1) * m - (D - 1) * m ^ 2 / 2) rb
  have t2 := abs_sub (-(D - 1) * m) ((D - 1) * m ^ 2 / 2)
  have hDM' : (D - 1) * M ≤ 1 / 4 := by nlinarith
  have f1 : (D - 1) * M ^ 2 ≤ M / 4 := by
    have := mul_le_mul_of_nonneg_right hDM' hM0; nlinarith
  have hM2 : M ^ 2 ≤ M := by nlinarith
  have f2 : D * M ^ 3 ≤ M / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hDM (sq_nonneg M)
    nlinarith
  rw [e1, e2] at t2
  nlinarith

theorem tfa_poly {D M m ra rb : ℝ} (hD : 2 ≤ D) (hM0 : 0 ≤ M) (hDM : D * M ≤ 1 / 4) (hm : |m| = M)
    (hra : |ra| ≤ D ^ 2 * M ^ 3) (hrb : |rb| ≤ D * M ^ 3) :
    |m ^ 3 * (D / 2 + D ^ 2 * m / 8 - (D - 1) ^ 2 / 2 - (D - 1) ^ 2 * m / 8) +
      ra * (-1 + m + D * m ^ 2 / 2 + ra / 2) +
      rb * (1 + (D - 1) * m + (D - 1) * m ^ 2 / 2 - rb / 2)| ≤ (6 * D ^ 2 + 4 * D) * M ^ 3 := by
  have hM1 : M ≤ 1 / 8 := by nlinarith
  have hm1 := abs_le.1 (show |m| ≤ 1 / 8 by rw [hm]; exact hM1)
  have hm2 : m ^ 2 ≤ 1 / 64 := by nlinarith
  have hQ1 : |D / 2 + D ^ 2 * m / 8 - (D - 1) ^ 2 / 2 - (D - 1) ^ 2 * m / 8| ≤ 2 * D ^ 2 := by
    have hdd : (D - 1) ^ 2 ≤ D ^ 2 := by nlinarith
    have a1 : |D ^ 2 * m| ≤ D ^ 2 / 8 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith
    have a2 : |(D - 1) ^ 2 * m| ≤ D ^ 2 / 8 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith
    have b1 := abs_le.1 a1
    have b2 := abs_le.1 a2
    have hdsq : D ≤ D ^ 2 := by nlinarith
    rw [abs_le]; constructor <;> nlinarith
  have hra1 : |ra| ≤ 1 := by
    have h0 : 0 ≤ D * M := by positivity
    have : (D * M) ^ 2 ≤ 1 := by nlinarith
    have : M ^ 3 ≤ M := pow_le_of_le_one hM0 (by linarith) (by norm_num)
    have : D ^ 2 * M ^ 3 ≤ 1 := by nlinarith
    linarith
  have hrb1 : |rb| ≤ 1 := by
    have : M ^ 3 ≤ M := pow_le_of_le_one hM0 (by linarith) (by norm_num)
    have : D * M ^ 3 ≤ 1 := by nlinarith
    linarith
  have hdm2 : 0 ≤ D * m ^ 2 ∧ D * m ^ 2 ≤ 1 := by
    refine ⟨by have : (0 : ℝ) ≤ D := by linarith
               positivity, ?_⟩
    have : M ^ 2 ≤ M := by nlinarith
    have hm2' : m ^ 2 = M ^ 2 := by rw [← hm, sq_abs]
    rw [hm2']; nlinarith
  have hQ2 : |-1 + m + D * m ^ 2 / 2 + ra / 2| ≤ 4 := by
    have := abs_le.1 hra1
    rw [abs_le]; constructor <;> linarith [hdm2.1, hdm2.2]
  have hd1m : |(D - 1) * m| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < D - 1), hm]; nlinarith
  have hd1m2 : 0 ≤ (D - 1) * m ^ 2 ∧ (D - 1) * m ^ 2 ≤ 1 := by
    refine ⟨by have : (0 : ℝ) ≤ D - 1 := by linarith
               positivity, ?_⟩
    nlinarith [hdm2.2, sq_nonneg m]
  have hQ3 : |1 + (D - 1) * m + (D - 1) * m ^ 2 / 2 - rb / 2| ≤ 4 := by
    have := abs_le.1 hrb1
    have := abs_le.1 hd1m
    rw [abs_le]; constructor <;> linarith [hd1m2.1, hd1m2.2]
  have s1 : |m ^ 3 * (D / 2 + D ^ 2 * m / 8 - (D - 1) ^ 2 / 2 - (D - 1) ^ 2 * m / 8)| ≤
      M ^ 3 * (2 * D ^ 2) := by
    rw [abs_mul, abs_pow, hm]; exact mul_le_mul_of_nonneg_left hQ1 (by positivity)
  have s2 : |ra * (-1 + m + D * m ^ 2 / 2 + ra / 2)| ≤ D ^ 2 * M ^ 3 * 4 := by
    rw [abs_mul]; exact mul_le_mul hra hQ2 (abs_nonneg _) (by positivity)
  have s3 : |rb * (1 + (D - 1) * m + (D - 1) * m ^ 2 / 2 - rb / 2)| ≤ D * M ^ 3 * 4 := by
    rw [abs_mul]; exact mul_le_mul hrb hQ3 (abs_nonneg _) (by positivity)
  have u1 := abs_add_le (m ^ 3 * (D / 2 + D ^ 2 * m / 8 - (D - 1) ^ 2 / 2 - (D - 1) ^ 2 * m / 8))
    (ra * (-1 + m + D * m ^ 2 / 2 + ra / 2))
  have u2 := abs_add_le (m ^ 3 * (D / 2 + D ^ 2 * m / 8 - (D - 1) ^ 2 / 2 - (D - 1) ^ 2 * m / 8) +
    ra * (-1 + m + D * m ^ 2 / 2 + ra / 2)) (rb * (1 + (D - 1) * m + (D - 1) * m ^ 2 / 2 - rb / 2))
  nlinarith

theorem tfa_final {D M X P la lb : ℝ} (hD : 2 ≤ D) (hM0 : 0 ≤ M) (hX : 4 * X = P - la + lb)
    (hP : |P| ≤ (6 * D ^ 2 + 4 * D) * M ^ 3) (hla : |la| ≤ 16 * M ^ 3)
    (hlb : |lb| ≤ 16 * D ^ 3 * M ^ 3) : |X| ≤ 10 * D ^ 3 * M ^ 3 := by
  have h4 : |4 * X| ≤ |P| + |la| + |lb| := by
    rw [hX]
    have u1 := abs_sub P la
    have u2 := abs_add_le (P - la) lb
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
  have hd3 : 6 * D ^ 2 + 4 * D + 16 + 16 * D ^ 3 ≤ 40 * D ^ 3 := by
    have h1 : 2 * D ^ 2 ≤ D ^ 3 := by nlinarith
    have h2 : 2 * D ≤ D ^ 2 := by nlinarith
    nlinarith
  have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM0 3
  have := mul_le_mul_of_nonneg_right hd3 hM3
  nlinarith

/-- **α-expansion**: `|α(m) + (d²-1)m²/8| ≤ 10 d³ |m|³` for `|m| ≤ 1/(4d)`. -/
theorem tf_alpha_expand (hd : 2 ≤ d) {m : ℝ} (hm : |m| ≤ 1 / (4 * d)) :
    |tfAlpha d m + ((d : ℝ) ^ 2 - 1) * m ^ 2 / 8| ≤ 10 * (d : ℝ) ^ 3 * |m| ^ 3 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hM0 : 0 ≤ |m| := abs_nonneg m
  have hdM : (d : ℝ) * |m| ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hm; nlinarith
  have hM1 : |m| ≤ 1 / 8 := by nlinarith
  have hdm : |(d : ℝ) * m| = d * |m| := by rw [abs_mul, abs_of_pos hd0]
  have hea_le : |Real.exp (d * m) - 1 - d * m - (d * m) ^ 2 / 2| ≤ (d * |m|) ^ 3 := by
    have := tf_exp3 (u := (d : ℝ) * m) (by rw [hdm]; linarith)
    rwa [hdm] at this
  have heb_le : |Real.exp m - 1 - m - m ^ 2 / 2| ≤ |m| ^ 3 := tf_exp3 (by linarith)
  set ra := (Real.exp (d * m) - 1 - d * m - (d * m) ^ 2 / 2) / d with hra
  set rb := -((d : ℝ) - 1) * (Real.exp m - 1 - m - m ^ 2 / 2) with hrb
  have hra_le : |ra| ≤ (d : ℝ) ^ 2 * |m| ^ 3 := by
    rw [hra, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    calc _ ≤ (d * |m|) ^ 3 := hea_le
      _ = (d : ℝ) ^ 2 * |m| ^ 3 * d := by ring
  have hrb_le : |rb| ≤ (d : ℝ) * |m| ^ 3 := by
    rw [hrb, abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < d - 1)]
    nlinarith [abs_nonneg (Real.exp m - 1 - m - m ^ 2 / 2)]
  have ha_eq : qd d + Real.exp (d * m) / d = 1 + (m + d * m ^ 2 / 2 + ra) := by
    rw [hra]; unfold qd; field_simp; ring
  have hB_eq : tfD d m = 1 + (-((d : ℝ) - 1) * m - ((d : ℝ) - 1) * m ^ 2 / 2 + rb) := by
    rw [hrb]; unfold tfD; ring
  have ha_le := tfa_a_le hd2 hM0 hdM rfl hra_le
  have hB_le := tfa_B_le hd2 hM0 hdM rfl hrb_le
  have hla := tf_log2 (show |m + d * m ^ 2 / 2 + ra| ≤ 1 / 2 by linarith)
  have hlb := tf_log2 (show |-((d : ℝ) - 1) * m - ((d : ℝ) - 1) * m ^ 2 / 2 + rb| ≤ 1 / 2 by
    linarith)
  have hD : 0 < tfD d m := by
    rw [hB_eq]
    have := neg_abs_le (-((d : ℝ) - 1) * m - ((d : ℝ) - 1) * m ^ 2 / 2 + rb); linarith
  have h4 := tf_alpha_eq hd m hD
  have hf : fScal d m = -Real.log (1 + (m + d * m ^ 2 / 2 + ra)) := by unfold fScal; rw [ha_eq]
  refine tfa_final hd2 hM0 (P := m ^ 3 * ((d : ℝ) / 2 + (d : ℝ) ^ 2 * m / 8 - ((d : ℝ) - 1) ^ 2 / 2 -
      ((d : ℝ) - 1) ^ 2 * m / 8) + ra * (-1 + m + d * m ^ 2 / 2 + ra / 2) +
      rb * (1 + ((d : ℝ) - 1) * m + ((d : ℝ) - 1) * m ^ 2 / 2 - rb / 2))
    (la := Real.log (1 + (m + d * m ^ 2 / 2 + ra)) - (m + d * m ^ 2 / 2 + ra) +
      (m + d * m ^ 2 / 2 + ra) ^ 2 / 2)
    (lb := Real.log (1 + (-((d : ℝ) - 1) * m - ((d : ℝ) - 1) * m ^ 2 / 2 + rb)) -
      (-((d : ℝ) - 1) * m - ((d : ℝ) - 1) * m ^ 2 / 2 + rb) +
      (-((d : ℝ) - 1) * m - ((d : ℝ) - 1) * m ^ 2 / 2 + rb) ^ 2 / 2) ?_
    (tfa_poly hd2 hM0 hdM rfl hra_le hrb_le) ?_ ?_
  · rw [mul_add, h4, hf, hB_eq]; ring
  · have : |m + d * m ^ 2 / 2 + ra| ^ 3 ≤ (2 * |m|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ha_le 3
    have e : (2 * |m|) ^ 3 = 8 * |m| ^ 3 := by ring
    linarith
  · have : |-((d : ℝ) - 1) * m - ((d : ℝ) - 1) * m ^ 2 / 2 + rb| ^ 3 ≤ (2 * d * |m|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hB_le 3
    have e : (2 * (d : ℝ) * |m|) ^ 3 = 8 * (d : ℝ) ^ 3 * |m| ^ 3 := by ring
    linarith

theorem tfh_u_bounds {D m e E F : ℝ} (hD : 2 ≤ D) (hm : |m| ≤ 1 / (8 * D ^ 2))
    (he : |e| ≤ 1 / (8 * D ^ 2)) (hE1 : |E - 1| ≤ 2 * |m|) (hF : |F - 1 - e| ≤ e ^ 2) :
    1 / 2 ≤ D - (D - 1) * E ∧
      |(-(D - 1) * E * (F - 1)) / (D - (D - 1) * E) + (D - 1) * e| ≤
        4 * D ^ 2 * (|m| * |e| + e ^ 2) := by
  have hD0 : 0 < D := by linarith
  have h8 : 32 ≤ 8 * D ^ 2 := by nlinarith
  have hm1 : |m| ≤ 1 / 32 := le_trans hm (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hDm : D * |m| ≤ 1 / 16 := by
    rw [le_div_iff₀ (by positivity)] at hm
    nlinarith [abs_nonneg m]
  have hE := abs_le.1 hE1
  have hdm0 : 0 ≤ D * |m| := by positivity
  have hDm' : (D - 1) * |E - 1| ≤ 1 / 8 := by
    have : (D - 1) * |E - 1| ≤ (D - 1) * (2 * |m|) :=
      mul_le_mul_of_nonneg_left hE1 (by linarith)
    nlinarith [abs_nonneg m]
  have hpos : 1 / 2 ≤ D - (D - 1) * E := by
    have h1 := abs_le.1 (show |(D - 1) * (E - 1)| ≤ 1 / 8 by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < D - 1)]; exact hDm')
    nlinarith
  refine ⟨hpos, ?_⟩
  have hX0 : 0 < D - (D - 1) * E := by linarith
  have key : (-(D - 1) * E * (F - 1)) / (D - (D - 1) * E) + (D - 1) * e =
      (D - 1) * (D * e * (1 - E) - E * (F - 1 - e)) / (D - (D - 1) * E) := by
    field_simp; ring
  rw [key, abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < D - 1), abs_of_pos hX0,
    div_le_iff₀ hX0]
  have hEle : E ≤ 2 := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hnum : |D * e * (1 - E) - E * (F - 1 - e)| ≤ 2 * D * (|m| * |e|) + 2 * e ^ 2 := by
    have a1 : |D * e * (1 - E)| ≤ D * |e| * (2 * |m|) := by
      rw [abs_mul, abs_mul, abs_of_pos hD0, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hE1 (by positivity)
    have a2 : |E * (F - 1 - e)| ≤ 2 * e ^ 2 := by
      rw [abs_mul, abs_of_nonneg hE0]
      nlinarith [abs_nonneg (F - 1 - e), sq_nonneg e]
    have := abs_sub (D * e * (1 - E)) (E * (F - 1 - e))
    nlinarith
  have hfac : (D - 1) * |D * e * (1 - E) - E * (F - 1 - e)| ≤
      (D - 1) * (2 * D * (|m| * |e|) + 2 * e ^ 2) :=
    mul_le_mul_of_nonneg_left hnum (by linarith)
  have hmeq : 0 ≤ |m| * |e| + e ^ 2 := by positivity
  have h2 : (D - 1) * (2 * D * (|m| * |e|) + 2 * e ^ 2) ≤ 2 * D ^ 2 * (|m| * |e| + e ^ 2) := by
    have hP : 0 ≤ |m| * |e| := mul_nonneg (abs_nonneg m) (abs_nonneg e)
    have hQ : 0 ≤ e ^ 2 := sq_nonneg e
    have a1 := mul_nonneg (show (0 : ℝ) ≤ 2 * D by linarith) hP
    have a2 := mul_nonneg (show (0 : ℝ) ≤ 2 * (D ^ 2 - D + 1) by nlinarith) hQ
    have e : 2 * D ^ 2 * (|m| * |e| + e ^ 2) - (D - 1) * (2 * D * (|m| * |e|) + 2 * e ^ 2) =
        2 * D * (|m| * |e|) + 2 * (D ^ 2 - D + 1) * e ^ 2 := by ring
    linarith
  have h3 : 2 * D ^ 2 * (|m| * |e| + e ^ 2) ≤
      4 * D ^ 2 * (|m| * |e| + e ^ 2) * (D - (D - 1) * E) := by
    have : 0 ≤ 4 * D ^ 2 * (|m| * |e| + e ^ 2) := by positivity
    nlinarith
  linarith

/-- **h-expansion**: `|h(m+e) - h(m) - ((3-d)/4) e| ≤ 3d² (|m||e| + e²)` for `|m|, |e| ≤ 1/(8d²)`. -/
theorem tf_h_expand (hd : 2 ≤ d) {m e : ℝ} (hm : |m| ≤ 1 / (8 * d ^ 2)) (he : |e| ≤ 1 / (8 * d ^ 2)) :
    |tfh d (m + e) - tfh d m - (3 - (d : ℝ)) / 4 * e| ≤ 3 * (d : ℝ) ^ 2 * (|m| * |e| + e ^ 2) := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h8 : 32 ≤ 8 * (d : ℝ) ^ 2 := by nlinarith
  have hsmall : 1 / (8 * (d : ℝ) ^ 2) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hm1 : |m| ≤ 1 := by linarith
  have he1 : |e| ≤ 1 := by linarith
  have hE1 := tf_exp_sub_one hm1
  have hF := Real.abs_exp_sub_one_sub_id_le he1
  obtain ⟨hpos, hru⟩ := tfh_u_bounds hD hm he hE1 hF
  set E := Real.exp m with hEdef
  set F := Real.exp e with hFdef
  set X := (d : ℝ) - ((d : ℝ) - 1) * E with hX
  have hX0 : 0 < X := by linarith
  set u := (-((d : ℝ) - 1) * E * (F - 1)) / X with hu
  have hXu : X * u = -((d : ℝ) - 1) * E * (F - 1) := by
    rw [hu]; field_simp
  have hDme : tfD d (m + e) = X * (1 + u) := by
    unfold tfD; rw [Real.exp_add, ← hEdef, ← hFdef, mul_add, mul_one, hXu, hX]; ring
  have hDm : tfD d m = X := by unfold tfD; rw [← hEdef, hX]
  -- `|u| ≤ d|e| ≤ 1/2`
  have hu_le : |u| ≤ (d : ℝ) * |e| := by
    have t := abs_sub (u + ((d : ℝ) - 1) * e) (((d : ℝ) - 1) * e)
    rw [add_sub_cancel_right] at t
    have e1 : |((d : ℝ) - 1) * e| = ((d : ℝ) - 1) * |e| := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < d - 1)]
    have hsum : 4 * (d : ℝ) ^ 2 * (|m| * |e| + e ^ 2) ≤ |e| := by
      have hme : |m| + |e| ≤ 2 * (1 / (8 * (d : ℝ) ^ 2)) := by
        have := add_le_add hm he; linarith
      have e2 : |m| * |e| + e ^ 2 = (|m| + |e|) * |e| := by rw [← sq_abs e]; ring
      rw [e2]
      have hc : 4 * (d : ℝ) ^ 2 * (2 * (1 / (8 * (d : ℝ) ^ 2))) = 1 := by field_simp; ring
      have : 4 * (d : ℝ) ^ 2 * (|m| + |e|) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hme (show (0 : ℝ) ≤ 4 * d ^ 2 by positivity)
        linarith
      have := mul_le_mul_of_nonneg_right this (abs_nonneg e)
      linarith
    linarith
  have hu_half : |u| ≤ 1 / 2 := by
    have : (d : ℝ) * |e| ≤ 1 / 8 := by
      rw [le_div_iff₀ (by positivity)] at he; nlinarith [abs_nonneg e]
    linarith
  have h1u : 0 < 1 + u := by have := neg_abs_le u; linarith
  have hlog : Real.log (tfD d (m + e)) - Real.log (tfD d m) = Real.log (1 + u) := by
    rw [hDme, hDm, Real.log_mul hX0.ne' h1u.ne']; ring
  have hlu := tf_log1 hu_half
  have hdiff : tfh d (m + e) - tfh d m - (3 - (d : ℝ)) / 4 * e =
      ((Real.log (1 + u) - u) + (u + ((d : ℝ) - 1) * e)) / 4 := by
    unfold tfh
    have : Real.log (tfD d (m + e)) / 4 - Real.log (tfD d m) / 4 = Real.log (1 + u) / 4 := by
      rw [← sub_div, hlog]
    linear_combination this
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have t := abs_add_le (Real.log (1 + u) - u) (u + ((d : ℝ) - 1) * e)
  have hu2 : u ^ 2 ≤ (d : ℝ) ^ 2 * e ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg u) hu_le 2
    rw [sq_abs, mul_pow, sq_abs] at this; exact this
  have hme : 0 ≤ |m| * |e| := by positivity
  nlinarith

/-! ## Averages over the letter -/

theorem tf_sum_range_id (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem tf_sum_range_sq (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = ((n : ℝ) - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `ι(ℓ) = i - (d-1)/2`, the centred 0-based position of the move. -/
noncomputable def tfIota (d : ℕ) (ℓ : Letter d) : ℝ := ((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2

theorem tf_avgL_pos (hd : 2 ≤ d) (f : Fin d → ℝ) :
    avgL (fun ℓ : Letter d => f ℓ.2) = (1 / (d : ℝ)) * ∑ i, f i := by
  rw [am_avgL_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  push_cast
  field_simp

theorem tf_iota_mean (hd : 2 ≤ d) : avgL (tfIota d) = 0 := by
  have h := tf_avgL_pos hd (fun i => ((i : ℕ) : ℝ) - ((d : ℝ) - 1) / 2)
  have e : tfIota d = fun ℓ : Letter d => ((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2 := rfl
  rw [e, h, Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) d,
    tf_sum_range_id]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem tf_iota_sq (hd : 2 ≤ d) :
    avgL (fun ℓ => tfIota d ℓ ^ 2) = ((d : ℝ) ^ 2 - 1) / 12 := by
  have h := tf_avgL_pos hd (fun i => (((i : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) ^ 2)
  have e : (fun ℓ : Letter d => tfIota d ℓ ^ 2) =
      fun ℓ : Letter d => (((ℓ.2 : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) ^ 2 := rfl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [e, h]
  have e2 : ∀ i : Fin d, (((i : ℕ) : ℝ) - ((d : ℝ) - 1) / 2) ^ 2 =
      ((i : ℕ) : ℝ) ^ 2 + (-((d : ℝ) - 1)) * ((i : ℕ) : ℝ) + ((d : ℝ) - 1) ^ 2 / 4 := by
    intro i; ring
  simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) ^ 2) d,
    Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) d, tf_sum_range_id, tf_sum_range_sq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem tf_iota_abs (ℓ : Letter d) : |tfIota d ℓ| ≤ d := by
  unfold tfIota
  have h1 : ((ℓ.2 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
    have : (ℓ.2 : ℕ) + 1 ≤ d := ℓ.2.isLt
    have : ((ℓ.2 : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast this
    linarith
  have h0 : (0 : ℝ) ≤ ((ℓ.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

theorem tf_avgL_sq_le (hd : 2 ≤ d) (f : Letter d → ℝ) :
    avgL f ^ 2 ≤ avgL (fun ℓ => f ℓ ^ 2) := by
  have h0 : 0 ≤ avgL (fun ℓ => (f ℓ - avgL f) ^ 2) := am_avgL_nonneg fun ℓ => sq_nonneg _
  have e1 : (fun ℓ => (f ℓ - avgL f) ^ 2) =
      fun ℓ => f ℓ ^ 2 + ((-2 * avgL f) * f ℓ + avgL f ^ 2) := by
    funext ℓ; ring
  rw [e1, am_avgL_add, am_avgL_add, am_avgL_smul, am_avgL_const hd] at h0
  nlinarith

theorem tf_avgL_abs_le (hd : 2 ≤ d) (f : Letter d → ℝ) :
    avgL (fun ℓ => |f ℓ|) ≤ Real.sqrt (avgL (fun ℓ => f ℓ ^ 2)) := by
  have h := tf_avgL_sq_le hd (fun ℓ => |f ℓ|)
  simp only [sq_abs] at h
  have h0 : 0 ≤ avgL (fun ℓ => |f ℓ|) := am_avgL_nonneg fun ℓ => abs_nonneg _
  calc avgL (fun ℓ => |f ℓ|) = Real.sqrt (avgL (fun ℓ => |f ℓ|) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ _ := Real.sqrt_le_sqrt h

theorem tf_abs_avgL_le (f : Letter d → ℝ) : |avgL f| ≤ avgL (fun ℓ => |f ℓ|) := by
  rw [abs_le]
  constructor
  · have := am_avgL_mono (f := fun ℓ => -|f ℓ|) (g := f) fun ℓ => neg_abs_le (f ℓ)
    have e : avgL (fun ℓ => -|f ℓ|) = -avgL (fun ℓ => |f ℓ|) := by
      have := am_avgL_smul (-1) (fun ℓ => |f ℓ|)
      simp only [neg_one_mul] at this; exact this
    linarith
  · exact am_avgL_mono fun ℓ => le_abs_self (f ℓ)

/-! ## The pure-real core of (9) -/

theorem tfc_t1 {p1 D1 K δ m v : ℝ} (hK : 0 ≤ K) (hp1 : 0 < p1) (hp2 : p1 ≤ 3)
    (hEW : |D1| ≤ K * (|m| ^ 3 + |m| * Real.sqrt v + v)) (hm3 : |m| ^ 3 ≤ δ * m ^ 2) :
    |p1 * D1| ≤ 3 * K * (δ * m ^ 2 + |m| * Real.sqrt v + v) := by
  rw [abs_mul, abs_of_pos hp1]
  have h1 : |D1| ≤ K * (δ * m ^ 2 + |m| * Real.sqrt v + v) :=
    le_trans hEW (mul_le_mul_of_nonneg_left (by linarith) hK)
  have h3 : p1 * |D1| ≤ 3 * |D1| := mul_le_mul_of_nonneg_right hp2 (abs_nonneg _)
  linarith

theorem tfc_t2 {p1 σ m D2 K v : ℝ} (hσ : |σ| = 1) (hp : p1 ^ 2 ≤ 7) (hD2 : |D2| ≤ K * Real.sqrt v) :
    |p1 ^ 2 * σ * m * D2| ≤ 7 * K * (|m| * Real.sqrt v) := by
  rw [abs_mul, abs_mul, abs_mul, hσ, abs_of_nonneg (sq_nonneg p1), mul_one]
  have h1 : |m| * |D2| ≤ |m| * (K * Real.sqrt v) := mul_le_mul_of_nonneg_left hD2 (abs_nonneg m)
  have h2 : 0 ≤ |m| * |D2| := mul_nonneg (abs_nonneg m) (abs_nonneg D2)
  have h3 : p1 ^ 2 * |m| * |D2| ≤ 7 * (|m| * |D2|) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hp h2
  linarith

theorem tfc_t3 {p1 D3 K δ m v : ℝ} (hK : 0 ≤ K) (hD3 : 0 ≤ D3) (hD3' : D3 ≤ K * (m ^ 4 + v))
    (hm4 : m ^ 4 ≤ δ * m ^ 2) (hp : p1 ^ 2 / 2 ≤ 4) :
    |p1 ^ 2 / 2 * D3| ≤ 4 * K * (δ * m ^ 2 + v) := by
  rw [abs_of_nonneg (by positivity)]
  have h1 : D3 ≤ K * (δ * m ^ 2 + v) := le_trans hD3' (mul_le_mul_of_nonneg_left (by linarith) hK)
  have h2 : p1 ^ 2 / 2 * D3 ≤ 4 * D3 := mul_le_mul_of_nonneg_right hp hD3
  linarith

theorem tfc_EU2 {D K σ m v D2 D3 : ℝ} (hK : 0 ≤ K) (hσ : |σ| = 1) (hm1 : |m| ≤ 1)
    (hD2 : |D2| ≤ K * Real.sqrt v) (hD3' : D3 ≤ K * (m ^ 4 + v)) :
    m ^ 2 * ((D ^ 2 - 1) / 12) + 2 * σ * m * D2 + D3 ≤
      (D ^ 2 + K) * m ^ 2 + 2 * K * (|m| * Real.sqrt v) + K * v := by
  have a1 : m ^ 2 * ((D ^ 2 - 1) / 12) ≤ D ^ 2 * m ^ 2 := by nlinarith [sq_nonneg m, sq_nonneg D]
  have a2 : 2 * σ * m * D2 ≤ 2 * K * (|m| * Real.sqrt v) := by
    have h : |2 * σ * m * D2| ≤ 2 * (|m| * (K * Real.sqrt v)) := by
      rw [abs_mul, abs_mul, abs_mul, hσ, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one]
      have := mul_le_mul_of_nonneg_left hD2 (abs_nonneg m)
      linarith
    have := le_abs_self (2 * σ * m * D2)
    linarith
  have a3 : D3 ≤ K * m ^ 2 + K * v := by
    have hm2 : m ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg m) hm1 2
      rwa [sq_abs, one_pow] at this
    have : m ^ 4 ≤ m ^ 2 := by
      have e : m ^ 4 = m ^ 2 * m ^ 2 := by ring
      rw [e]; exact mul_le_of_le_one_right (sq_nonneg m) hm2
    have := mul_le_mul_of_nonneg_left this hK
    linarith
  linarith

theorem tfc_t4 {D K Kd δ m v EU2 Er : ℝ} (hK : 0 ≤ K) (hKd : 0 ≤ Kd) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hv : 0 ≤ v) (hEr : |Er| ≤ Kd * δ * EU2)
    (hEU2le : EU2 ≤ (D ^ 2 + K) * m ^ 2 + 2 * K * (|m| * Real.sqrt v) + K * v)
    (hDK : 0 ≤ D ^ 2 + K) :
    |Er| ≤ Kd * (D ^ 2 + K) * (δ * m ^ 2) + 2 * Kd * K * (|m| * Real.sqrt v) + Kd * K * v := by
  have hKdδ : 0 ≤ Kd * δ := mul_nonneg hKd hδ0
  have h1 := mul_le_mul_of_nonneg_left hEU2le hKdδ
  have hsv : 0 ≤ |m| * Real.sqrt v := mul_nonneg (abs_nonneg m) (Real.sqrt_nonneg v)
  have b1 : Kd * δ * (2 * K * (|m| * Real.sqrt v)) ≤ 2 * Kd * K * (|m| * Real.sqrt v) := by
    have h0 : 0 ≤ Kd * (2 * K * (|m| * Real.sqrt v)) := by positivity
    have := mul_le_mul_of_nonneg_left hδ1 h0
    linarith
  have b2 : Kd * δ * (K * v) ≤ Kd * K * v := by
    have h0 : 0 ≤ Kd * (K * v) := by positivity
    have := mul_le_mul_of_nonneg_left hδ1 h0
    linarith
  have b0 : Kd * δ * ((D ^ 2 + K) * m ^ 2) = Kd * (D ^ 2 + K) * (δ * m ^ 2) := by ring
  have e : Kd * δ * ((D ^ 2 + K) * m ^ 2 + 2 * K * (|m| * Real.sqrt v) + K * v) =
      Kd * δ * ((D ^ 2 + K) * m ^ 2) + Kd * δ * (2 * K * (|m| * Real.sqrt v)) +
        Kd * δ * (K * v) := by ring
  linarith

theorem tfab_core {D K Kd δ p1 σ m g v EZ EW EU2 Er D2 D3 : ℝ}
    (hK : 0 ≤ K) (hKd : 0 ≤ Kd) (hδ1 : δ ≤ 1) (hp1 : 2 ≤ p1) (hp2 : p1 ≤ 5 / 2)
    (hσ : |σ| = 1) (hm : |m| ≤ δ) (hv : 0 ≤ v)
    (hEZ : EZ = 1 + p1 * EW + p1 ^ 2 / 2 * EU2 + Er)
    (hEU2 : EU2 = m ^ 2 * ((D ^ 2 - 1) / 12) + 2 * σ * m * D2 + D3)
    (hEW : |EW - σ * g + (D ^ 2 - 1) * m ^ 2 / 8| ≤ K * (|m| ^ 3 + |m| * Real.sqrt v + v))
    (hD2 : |D2| ≤ K * Real.sqrt v) (hD3 : 0 ≤ D3) (hD3' : D3 ≤ K * (m ^ 4 + v))
    (hEr : |Er| ≤ Kd * δ * EU2) :
    |EZ - 1 - σ * p1 * g + p1 * (D ^ 2 - 1) * (3 - p1) / 24 * m ^ 2| ≤
      (7 * K + Kd * (D ^ 2 + K)) * (δ * m ^ 2) + (10 * K + 2 * Kd * K) * (|m| * Real.sqrt v) +
        (7 * K + Kd * K) * v := by
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg m) hm
  have hm1 : |m| ≤ 1 := le_trans hm hδ1
  have hm3 : |m| ^ 3 ≤ δ * m ^ 2 := by
    rw [pow_succ', ← sq_abs m]; exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have hm4 : m ^ 4 ≤ δ * m ^ 2 := by
    have e : m ^ 4 = |m| * (|m| * m ^ 2) := by rw [← mul_assoc, ← sq, sq_abs]; ring
    rw [e]
    have h1 : |m| * m ^ 2 ≤ m ^ 2 := mul_le_of_le_one_left (sq_nonneg m) hm1
    have h2 : |m| * (|m| * m ^ 2) ≤ |m| * m ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg m)
    have h3 : |m| * m ^ 2 ≤ δ * m ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg m)
    linarith
  have ident : EZ - 1 - σ * p1 * g + p1 * (D ^ 2 - 1) * (3 - p1) / 24 * m ^ 2 =
      p1 * (EW - σ * g + (D ^ 2 - 1) * m ^ 2 / 8) + p1 ^ 2 * σ * m * D2 + p1 ^ 2 / 2 * D3 + Er := by
    rw [hEZ, hEU2]; ring
  have t1 := tfc_t1 (p1 := p1) hK (by linarith) (by linarith) hEW hm3
  have t2 := tfc_t2 (p1 := p1) (m := m) hσ (by nlinarith) hD2
  have t3 := tfc_t3 (p1 := p1) hK hD3 hD3' hm4 (by nlinarith)
  have hDK : 0 ≤ D ^ 2 + K := by positivity
  have t4 := tfc_t4 hK hKd hδ0 hδ1 hv hEr (hEU2 ▸ tfc_EU2 hK hσ hm1 hD2 hD3') hDK
  rw [ident]
  have u1 := abs_add_le (p1 * (EW - σ * g + (D ^ 2 - 1) * m ^ 2 / 8) + p1 ^ 2 * σ * m * D2 +
    p1 ^ 2 / 2 * D3) Er
  have u2 := abs_add_le (p1 * (EW - σ * g + (D ^ 2 - 1) * m ^ 2 / 8) + p1 ^ 2 * σ * m * D2)
    (p1 ^ 2 / 2 * D3)
  have u3 := abs_add_le (p1 * (EW - σ * g + (D ^ 2 - 1) * m ^ 2 / 8)) (p1 ^ 2 * σ * m * D2)
  have e : (7 * K + Kd * (D ^ 2 + K)) * (δ * m ^ 2) + (10 * K + 2 * Kd * K) * (|m| * Real.sqrt v) +
      (7 * K + Kd * K) * v = 3 * K * (δ * m ^ 2 + |m| * Real.sqrt v + v) +
        7 * K * (|m| * Real.sqrt v) + 4 * K * (δ * m ^ 2 + v) +
        (Kd * (D ^ 2 + K) * (δ * m ^ 2) + 2 * Kd * K * (|m| * Real.sqrt v) + Kd * K * v) := by ring
  rw [e]
  linarith

/-! ## The averaged expansion -/

theorem tf_exp_pt {u : ℝ} (hu : |u| ≤ 1) : |Real.exp u - 1 - u - u ^ 2 / 2| ≤ |u| * u ^ 2 := by
  calc _ ≤ |u| ^ 3 := tf_exp3 hu
    _ = |u| * u ^ 2 := by rw [pow_succ', sq_abs]

theorem tf_third_pt {p1 U W A : ℝ} (hp : 0 < p1) (hp2 : p1 ≤ 5 / 2) (hu : |p1 * U| ≤ 1)
    (hW : |W| ≤ 1) (hA : 0 ≤ A) (hU2 : U ^ 2 ≤ 2 * A + 2 * W ^ 2) :
    (Real.exp (p1 * U) - 1 - p1 * (U - W)) ^ 2 ≤ 640 * A ^ 2 + 660 * W ^ 2 := by
  set x := Real.exp (p1 * U) - 1 - p1 * U with hx
  have hxb : |x| ≤ (p1 * U) ^ 2 := Real.abs_exp_sub_one_sub_id_le hu
  have hx2 : x ^ 2 ≤ ((p1 * U) ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hxb 2
    rwa [sq_abs] at this
  have hW2 : W ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg W) hW 2
    rwa [sq_abs, one_pow] at this
  have hW4 : W ^ 4 ≤ W ^ 2 := by
    have e : W ^ 4 = W ^ 2 * W ^ 2 := by ring
    rw [e]; exact mul_le_of_le_one_right (sq_nonneg W) hW2
  have hU4 : (U ^ 2) ^ 2 ≤ 8 * A ^ 2 + 8 * W ^ 2 := by
    have h0 : 0 ≤ U ^ 2 := sq_nonneg U
    have h1 : (U ^ 2) ^ 2 ≤ (2 * A + 2 * W ^ 2) ^ 2 := pow_le_pow_left₀ h0 hU2 2
    have h2 : 2 * A * W ^ 2 ≤ A ^ 2 + W ^ 4 := by nlinarith [sq_nonneg (A - W ^ 2)]
    nlinarith
  have hp4 : p1 ^ 4 ≤ 40 := by
    have : p1 ^ 2 ≤ 25 / 4 := by nlinarith
    nlinarith
  have hpU : ((p1 * U) ^ 2) ^ 2 = p1 ^ 4 * (U ^ 2) ^ 2 := by ring
  have h3 : ((p1 * U) ^ 2) ^ 2 ≤ 40 * (8 * A ^ 2 + 8 * W ^ 2) := by
    rw [hpU]
    have hnn : 0 ≤ (U ^ 2) ^ 2 := by positivity
    calc p1 ^ 4 * (U ^ 2) ^ 2 ≤ 40 * (U ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hp4 hnn
      _ ≤ 40 * (8 * A ^ 2 + 8 * W ^ 2) := by linarith
  have e : Real.exp (p1 * U) - 1 - p1 * (U - W) = x + p1 * W := by rw [hx]; ring
  rw [e]
  have h4 : (x + p1 * W) ^ 2 ≤ 2 * x ^ 2 + 2 * (p1 * W) ^ 2 := by nlinarith [sq_nonneg (x - p1 * W)]
  have h5 : (p1 * W) ^ 2 ≤ 7 * W ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg W)
  have h6 : 2 * x ^ 2 + 2 * (p1 * W) ^ 2 ≤ 2 * ((p1 * U) ^ 2) ^ 2 + 2 * (7 * W ^ 2) :=
    add_le_add (mul_le_mul_of_nonneg_left hx2 (by norm_num)) (mul_le_mul_of_nonneg_left h5 (by norm_num))
  have hW0 := sq_nonneg W
  linarith

theorem tf_avgL_lin3 (hd : 2 ≤ d) (a b c : ℝ) (f g h : Letter d → ℝ) :
    avgL (fun ℓ => a + b * f ℓ + c * g ℓ + h ℓ) = a + b * avgL f + c * avgL g + avgL h := by
  rw [am_avgL_add, am_avgL_add, am_avgL_add, am_avgL_const hd, am_avgL_smul, am_avgL_smul]

theorem tfA_ident (hd : 2 ≤ d) (p1 σ m : ℝ) (W : Letter d → ℝ) (hσ2 : σ ^ 2 = 1) :
    avgL (fun ℓ => Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ))) =
      1 + p1 * avgL W + p1 ^ 2 / 2 * avgL (fun ℓ => (σ * tfIota d ℓ * m + W ℓ) ^ 2) +
        avgL (fun ℓ => Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ)) - 1 -
          p1 * (σ * tfIota d ℓ * m + W ℓ) - (p1 * (σ * tfIota d ℓ * m + W ℓ)) ^ 2 / 2) ∧
    avgL (fun ℓ => (σ * tfIota d ℓ * m + W ℓ) ^ 2) = m ^ 2 * (((d : ℝ) ^ 2 - 1) / 12) +
      2 * σ * m * avgL (fun ℓ => tfIota d ℓ * W ℓ) + avgL (fun ℓ => W ℓ ^ 2) := by
  constructor
  · have e : (fun ℓ => Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ))) =
        fun ℓ => 1 + p1 * (σ * tfIota d ℓ * m + W ℓ) + p1 ^ 2 / 2 * (σ * tfIota d ℓ * m + W ℓ) ^ 2 +
          (Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ)) - 1 - p1 * (σ * tfIota d ℓ * m + W ℓ) -
            (p1 * (σ * tfIota d ℓ * m + W ℓ)) ^ 2 / 2) := by
      funext ℓ; ring
    rw [e, tf_avgL_lin3 hd]
    have e2 : (fun ℓ => σ * tfIota d ℓ * m + W ℓ) =
        fun ℓ => 0 + (σ * m) * tfIota d ℓ + 0 * tfIota d ℓ + W ℓ := by
      funext ℓ; ring
    rw [e2, tf_avgL_lin3 hd, tf_iota_mean hd]; ring
  · have e : (fun ℓ => (σ * tfIota d ℓ * m + W ℓ) ^ 2) = fun ℓ => 0 + (σ ^ 2 * m ^ 2) *
        tfIota d ℓ ^ 2 + (2 * σ * m) * (tfIota d ℓ * W ℓ) + W ℓ ^ 2 := by
      funext ℓ; ring
    rw [e, tf_avgL_lin3 hd (f := fun ℓ => tfIota d ℓ ^ 2), tf_iota_sq hd, hσ2]; ring

theorem tfA_rpt {p1 U B : ℝ} (hp : 0 < p1) (hp2 : p1 ≤ 5 / 2) (hU : |U| ≤ B) (hpB : p1 * B ≤ 1) :
    |Real.exp (p1 * U) - 1 - p1 * U - (p1 * U) ^ 2 / 2| ≤ 125 / 8 * B * U ^ 2 := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg U) hU
  have hpU : |p1 * U| ≤ 1 := by
    rw [abs_mul, abs_of_pos hp]
    have := mul_le_mul_of_nonneg_left hU hp.le; linarith
  have h := tf_exp_pt hpU
  have h2 : |p1 * U| * (p1 * U) ^ 2 ≤ (p1 * B) * (p1 ^ 2 * U ^ 2) := by
    rw [mul_pow]
    apply mul_le_mul _ le_rfl (by positivity) (by positivity)
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hU hp.le
  have hp3 : p1 ^ 3 ≤ 125 / 8 := by nlinarith
  have e : (p1 * B) * (p1 ^ 2 * U ^ 2) = p1 ^ 3 * (B * U ^ 2) := by ring
  have h0 : 0 ≤ B * U ^ 2 := by positivity
  have h3 : p1 ^ 3 * (B * U ^ 2) ≤ 125 / 8 * (B * U ^ 2) := mul_le_mul_of_nonneg_right hp3 h0
  have e2 : 125 / 8 * B * U ^ 2 = 125 / 8 * (B * U ^ 2) := by ring
  linarith

theorem tfA_claim12 {D C C1 p1 σ m g v EZ : ℝ} (hD : 2 ≤ D) (hp1 : 2 ≤ p1) (hp2 : p1 ≤ 5 / 2)
    (hσ : |σ| = 1) (hv : 0 ≤ v) (hC1 : 0 ≤ C1) (hC : C1 + D ^ 2 + 3 ≤ C)
    (hErr : |EZ - 1 - σ * p1 * g + p1 * (D ^ 2 - 1) * (3 - p1) / 24 * m ^ 2| ≤
      m ^ 2 / 16 + C1 * v) :
    EZ ≤ 1 + σ * p1 * g - (1 / 16) * m ^ 2 + C * v ∧ |EZ - 1| ≤ C * (|g| + m ^ 2 + v) := by
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have hc0lo : 1 / 8 ≤ p1 * (D ^ 2 - 1) * (3 - p1) / 24 := by
    have h1 : 3 ≤ D ^ 2 - 1 := by nlinarith
    have h3 : 6 ≤ p1 * (D ^ 2 - 1) := by nlinarith
    have h4 : 6 * (1 / 2) ≤ p1 * (D ^ 2 - 1) * (3 - p1) :=
      mul_le_mul h3 (by linarith) (by norm_num) (by nlinarith)
    linarith
  have hc0hi : p1 * (D ^ 2 - 1) * (3 - p1) / 24 ≤ D ^ 2 := by
    have h1 : 0 ≤ D ^ 2 - 1 := by nlinarith
    have h3 : p1 * (D ^ 2 - 1) ≤ 3 * (D ^ 2 - 1) := mul_le_mul_of_nonneg_right (by linarith) h1
    have h4 : p1 * (D ^ 2 - 1) * (3 - p1) ≤ 3 * (D ^ 2 - 1) * 1 :=
      mul_le_mul h3 (by linarith) (by linarith) (by positivity)
    nlinarith
  have hE := abs_le.1 hErr
  have hc1 := mul_le_mul_of_nonneg_right hc0lo hm2
  have hc2 := mul_le_mul_of_nonneg_right hc0hi hm2
  have hCv : C1 * v ≤ C * v := mul_le_mul_of_nonneg_right (by nlinarith) hv
  refine ⟨by linarith, ?_⟩
  have hg : |σ * p1 * g| ≤ 3 * |g| := by
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos (by linarith : (0 : ℝ) < p1)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg g)
  have hgg := abs_le.1 hg
  have g0 := abs_nonneg g
  have e1 : 3 * |g| ≤ C * |g| := mul_le_mul_of_nonneg_right (by nlinarith) g0
  have e2 : (D ^ 2 + 1 / 16) * m ^ 2 ≤ C * m ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) hm2
  rw [abs_le]
  constructor <;> nlinarith

theorem tfA_claim3 (hd : 2 ≤ d) {K C p1 σ m v : ℝ} (W : Letter d → ℝ) (hK : 0 ≤ K)
    (hp1 : 2 ≤ p1) (hp2 : p1 ≤ 5 / 2) (hσ : |σ| = 1) (hv : 0 ≤ v)
    (hpU : ∀ ℓ, |p1 * (σ * tfIota d ℓ * m + W ℓ)| ≤ 1) (hWl : ∀ ℓ, |W ℓ| ≤ 1)
    (hW2 : avgL (fun ℓ => W ℓ ^ 2) ≤ K * (m ^ 4 + v))
    (hC : 640 * (d : ℝ) ^ 4 + 660 * K + 1 ≤ C) :
    avgL (fun ℓ => (Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ)) - 1 -
        σ * p1 * tfIota d ℓ * m) ^ 2) ≤ (C * (Real.sqrt v + m ^ 2)) ^ 2 := by
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have hpt : ∀ ℓ, (Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ)) - 1 - σ * p1 * tfIota d ℓ * m) ^ 2 ≤
      640 * ((d : ℝ) ^ 2 * m ^ 2) ^ 2 + 660 * W ℓ ^ 2 := by
    intro ℓ
    have hA : 0 ≤ (d : ℝ) ^ 2 * m ^ 2 := by positivity
    have hι2 : tfIota d ℓ ^ 2 ≤ (d : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (tf_iota_abs ℓ) 2
      rwa [sq_abs] at this
    have e : (σ * tfIota d ℓ * m) ^ 2 = tfIota d ℓ ^ 2 * m ^ 2 := by
      rw [mul_pow, mul_pow, hσ2, one_mul]
    have h1 : (σ * tfIota d ℓ * m) ^ 2 ≤ (d : ℝ) ^ 2 * m ^ 2 := by
      rw [e]; exact mul_le_mul_of_nonneg_right hι2 hm2
    have hU2 : (σ * tfIota d ℓ * m + W ℓ) ^ 2 ≤ 2 * ((d : ℝ) ^ 2 * m ^ 2) + 2 * W ℓ ^ 2 := by
      nlinarith [sq_nonneg (σ * tfIota d ℓ * m - W ℓ)]
    have h := tf_third_pt (by linarith : (0 : ℝ) < p1) hp2 (hpU ℓ) (hWl ℓ) hA hU2
    have e2 : Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ)) - 1 - σ * p1 * tfIota d ℓ * m =
        Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ)) - 1 -
          p1 * ((σ * tfIota d ℓ * m + W ℓ) - W ℓ) := by ring
    rw [e2]; exact h
  have hav := am_avgL_mono hpt
  have e : avgL (fun ℓ => 640 * ((d : ℝ) ^ 2 * m ^ 2) ^ 2 + 660 * W ℓ ^ 2) =
      640 * ((d : ℝ) ^ 2 * m ^ 2) ^ 2 + 660 * avgL (fun ℓ => W ℓ ^ 2) := by
    rw [am_avgL_add, am_avgL_const hd, am_avgL_smul]
  rw [e] at hav
  have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
  have hfin : 640 * ((d : ℝ) ^ 2 * m ^ 2) ^ 2 + 660 * avgL (fun ℓ => W ℓ ^ 2) ≤
      (640 * (d : ℝ) ^ 4 + 660 * K) * (m ^ 4 + v) := by
    have := mul_le_mul_of_nonneg_left hW2 (by norm_num : (0 : ℝ) ≤ 660)
    have e2 : ((d : ℝ) ^ 2 * m ^ 2) ^ 2 = (d : ℝ) ^ 4 * m ^ 4 := by ring
    rw [e2]
    have h0 : 0 ≤ (d : ℝ) ^ 4 * v := by positivity
    nlinarith
  have hsq2 : m ^ 4 + v ≤ (Real.sqrt v + m ^ 2) ^ 2 := by
    have : (Real.sqrt v + m ^ 2) ^ 2 = v + 2 * Real.sqrt v * m ^ 2 + m ^ 4 := by
      rw [add_sq, hsq]; ring
    rw [this]
    have : 0 ≤ 2 * Real.sqrt v * m ^ 2 := by positivity
    linarith
  have hA0 : 0 ≤ 640 * (d : ℝ) ^ 4 + 660 * K := by positivity
  have hCA : 640 * (d : ℝ) ^ 4 + 660 * K ≤ C ^ 2 := by nlinarith
  calc _ ≤ 640 * ((d : ℝ) ^ 2 * m ^ 2) ^ 2 + 660 * avgL (fun ℓ => W ℓ ^ 2) := hav
    _ ≤ (640 * (d : ℝ) ^ 4 + 660 * K) * (m ^ 4 + v) := hfin
    _ ≤ C ^ 2 * (Real.sqrt v + m ^ 2) ^ 2 :=
        mul_le_mul hCA hsq2 (by positivity) (by positivity)
    _ = (C * (Real.sqrt v + m ^ 2)) ^ 2 := by ring

theorem tfA_amgm {c2 m v : ℝ} (hv : 0 ≤ v) :
    c2 * (|m| * Real.sqrt v) ≤ m ^ 2 / 32 + 8 * c2 ^ 2 * v := by
  have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
  have h := sq_nonneg (|m| - 16 * c2 * Real.sqrt v)
  have e : (|m| - 16 * c2 * Real.sqrt v) ^ 2 =
      m ^ 2 - 32 * (c2 * (|m| * Real.sqrt v)) + 256 * c2 ^ 2 * Real.sqrt v ^ 2 := by
    rw [← sq_abs m]; ring
  rw [e, hsq] at h
  linarith

/-- **The averaged Taylor expansion (9)** for `Z = exp(p₁(σ ι m + W))`, from moment hypotheses
on `W` (`K` fixed): all three conclusions of scale.md (9) with `c = 1/16`. -/
theorem tf_abstract (hd : 2 ≤ d) (K : ℝ) (hK : 0 ≤ K) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ p1 : ℝ, 2 ≤ p1 → p1 ≤ 5 / 2 →
      ∀ (σ m g v : ℝ) (W : Letter d → ℝ), |σ| = 1 → |m| ≤ δ → 0 ≤ v →
      |avgL W - σ * g + ((d : ℝ) ^ 2 - 1) * m ^ 2 / 8| ≤ K * (|m| ^ 3 + |m| * Real.sqrt v + v) →
      avgL (fun ℓ => W ℓ ^ 2) ≤ K * (m ^ 4 + v) →
      |avgL (fun ℓ => tfIota d ℓ * W ℓ)| ≤ K * Real.sqrt v →
      (∀ ℓ, |W ℓ| ≤ K * δ) →
      avgL (fun ℓ => Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ))) ≤
          1 + σ * p1 * g - (1 / 16) * m ^ 2 + C * v ∧
      |avgL (fun ℓ => Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ))) - 1| ≤
          C * (|g| + m ^ 2 + v) ∧
      avgL (fun ℓ => (Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ)) - 1 -
          σ * p1 * tfIota d ℓ * m) ^ 2) ≤ (C * (Real.sqrt v + m ^ 2)) ^ 2 := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨Kd0, hKd0⟩ : ∃ x : ℝ, x = d + K := ⟨_, rfl⟩
  have hKd00 : 0 ≤ Kd0 := by rw [hKd0]; positivity
  obtain ⟨Kd, hKd⟩ : ∃ x : ℝ, x = 125 / 8 * Kd0 := ⟨_, rfl⟩
  have hKd_0 : 0 ≤ Kd := by rw [hKd]; positivity
  obtain ⟨c1, hc1⟩ : ∃ x : ℝ, x = 7 * K + Kd * ((d : ℝ) ^ 2 + K) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ x : ℝ, x = 10 * K + 2 * Kd * K := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ x : ℝ, x = 7 * K + Kd * K := ⟨_, rfl⟩
  have hc1_0 : 0 ≤ c1 := by rw [hc1]; positivity
  have hc3_0 : 0 ≤ c3 := by rw [hc3]; positivity
  obtain ⟨den, hden_def⟩ : ∃ x : ℝ, x = 32 * c1 + 3 * Kd0 + 3 * K + 1 := ⟨_, rfl⟩
  have hden : 0 < den := by rw [hden_def]; positivity
  obtain ⟨C1, hC1⟩ : ∃ x : ℝ, x = c3 + 8 * c2 ^ 2 := ⟨_, rfl⟩
  have hC1_0 : 0 ≤ C1 := by rw [hC1]; positivity
  refine ⟨1 / den, C1 + (d : ℝ) ^ 2 + 3 + (640 * (d : ℝ) ^ 4 + 660 * K) + 1, by positivity,
    by positivity, ?_⟩
  intro δ hδ0 hδ p1 hp1 hp2 σ m g v W hσ hm hv hEW hW2 hιW hWb
  have hδden : δ * den ≤ 1 := by rw [le_div_iff₀ hden] at hδ; linarith
  have eden : δ * den = 32 * (c1 * δ) + 3 * (Kd0 * δ) + 3 * (K * δ) + δ := by
    rw [hden_def]; ring
  have n1 : 0 ≤ c1 * δ := mul_nonneg hc1_0 hδ0.le
  have n2 : 0 ≤ Kd0 * δ := mul_nonneg hKd00 hδ0.le
  have n3 : 0 ≤ K * δ := mul_nonneg hK hδ0.le
  have hδ1 : δ ≤ 1 := by linarith
  have hδc1 : c1 * δ ≤ 1 / 32 := by linarith
  have hKdδ : Kd0 * δ ≤ 1 / 3 := by linarith
  have hKδ : K * δ ≤ 1 := by linarith
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hUb : ∀ ℓ, |σ * tfIota d ℓ * m + W ℓ| ≤ Kd0 * δ := by
    intro ℓ
    have h1 : |σ * tfIota d ℓ * m| ≤ d * δ := by
      rw [abs_mul, abs_mul, hσ, one_mul]
      exact mul_le_mul (tf_iota_abs ℓ) hm (abs_nonneg m) (by positivity)
    have h2 := abs_add_le (σ * tfIota d ℓ * m) (W ℓ)
    have h3 := hWb ℓ
    have e : Kd0 * δ = d * δ + K * δ := by rw [hKd0]; ring
    linarith
  have hpB : p1 * (Kd0 * δ) ≤ 1 := by
    have := mul_le_mul hp2 hKdδ n2 (by norm_num : (0 : ℝ) ≤ 5 / 2)
    linarith
  have hpU : ∀ ℓ, |p1 * (σ * tfIota d ℓ * m + W ℓ)| ≤ 1 := by
    intro ℓ
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < p1)]
    have := mul_le_mul_of_nonneg_left (hUb ℓ) (by linarith : (0 : ℝ) ≤ p1)
    linarith
  obtain ⟨hEZ, hEU2⟩ := tfA_ident hd p1 σ m W hσ2
  have hEr : |avgL (fun ℓ => Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ)) - 1 -
      p1 * (σ * tfIota d ℓ * m + W ℓ) - (p1 * (σ * tfIota d ℓ * m + W ℓ)) ^ 2 / 2)| ≤
      Kd * δ * avgL (fun ℓ => (σ * tfIota d ℓ * m + W ℓ) ^ 2) := by
    refine le_trans (tf_abs_avgL_le _) ?_
    refine le_trans (am_avgL_mono fun ℓ => tfA_rpt (by linarith) hp2 (hUb ℓ) hpB) (le_of_eq ?_)
    rw [← am_avgL_smul]
    congr 1; funext ℓ; rw [hKd]; ring
  have hD3 : 0 ≤ avgL (fun ℓ => W ℓ ^ 2) := am_avgL_nonneg fun ℓ => sq_nonneg _
  have core := tfab_core (D := (d : ℝ)) hK hKd_0 hδ1 hp1 hp2 hσ hm hv hEZ hEU2 hEW hιW hD3 hW2 hEr
  rw [← hc1, ← hc2, ← hc3] at core
  have ham := tfA_amgm (c2 := c2) (m := m) hv
  have hc1m : c1 * (δ * m ^ 2) ≤ m ^ 2 / 32 := by
    have := mul_le_mul_of_nonneg_right hδc1 (sq_nonneg m)
    have e : c1 * (δ * m ^ 2) = c1 * δ * m ^ 2 := by ring
    linarith
  have hErr : |avgL (fun ℓ => Real.exp (p1 * (σ * tfIota d ℓ * m + W ℓ))) - 1 - σ * p1 * g +
      p1 * ((d : ℝ) ^ 2 - 1) * (3 - p1) / 24 * m ^ 2| ≤ m ^ 2 / 16 + C1 * v := by
    have : c3 * v + 8 * c2 ^ 2 * v = C1 * v := by rw [hC1]; ring
    linarith
  obtain ⟨h1, h2⟩ := tfA_claim12 hD hp1 hp2 hσ hv hC1_0
    (C := C1 + (d : ℝ) ^ 2 + 3 + (640 * (d : ℝ) ^ 4 + 660 * K) + 1)
    (by have : 0 ≤ 640 * (d : ℝ) ^ 4 + 660 * K := by positivity
        linarith) hErr
  refine ⟨h1, h2, ?_⟩
  exact tfA_claim3 hd W hK hp1 hp2 hσ hv hpU (fun ℓ => le_trans (hWb ℓ) hKδ) hW2
    (by have := sq_nonneg (d : ℝ)
        linarith)

/-! ## Row data: an order-dependent family `y π j` with order-independent sum `d m` -/

section Row

variable (y : Equiv.Perm (Fin d) → Fin d → ℝ) (m : ℝ)

/-- `Σ_{j<i} (y_j - m)` for the move `ℓ = (π, i)`. -/
noncomputable def tfS (ℓ : Letter d) : ℝ := ∑ j ∈ univ.filter (fun j => j < ℓ.2), (y ℓ.1 j - m)

/-- The deviation `y_i - m` of the selected child. -/
noncomputable def tfE (ℓ : Letter d) : ℝ := y ℓ.1 ℓ.2 - m

/-- The linear part `L^±` of `U^±` (minus sign: `Σ_{j>i} e_j = -e_i - Σ_{j<i} e_j`). -/
noncomputable def tfL (plus : Bool) (ℓ : Letter d) : ℝ :=
  (if plus then tfS y m ℓ else -tfS y m ℓ - tfE y m ℓ) + (3 - (d : ℝ)) / 4 * tfE y m ℓ

/-- The nonlinear child remainder `ρ = h(y_i) - h(m) - ((3-d)/4) e_i`. -/
noncomputable def tfRho (ℓ : Letter d) : ℝ :=
  tfh d (y ℓ.1 ℓ.2) - tfh d m - (3 - (d : ℝ)) / 4 * tfE y m ℓ

/-- `W^± = α(m) + L^± + ρ`, so that `U^± = ±ι m + W^±`. -/
noncomputable def tfW (plus : Bool) (ℓ : Letter d) : ℝ := tfAlpha d m + tfL y m plus ℓ + tfRho y m ℓ

end Row

theorem tf_card_lt (i : Fin d) : ((univ.filter (fun j : Fin d => j < i)).card : ℝ) = (i : ℕ) := by
  have : univ.filter (fun j : Fin d => j < i) = Finset.Iio i := by ext j; simp
  rw [this, Fin.card_Iio]

theorem tf_avgL_letter (hd : 2 ≤ d) (F : Equiv.Perm (Fin d) → Fin d → ℝ) :
    avgL (fun ℓ : Letter d => F ℓ.1 ℓ.2) =
      (((d.factorial * d : ℕ) : ℝ))⁻¹ * ∑ π, ∑ i, F π i := am_avgL_eq _

theorem tf_avg_y (hd : 2 ≤ d) (y : Equiv.Perm (Fin d) → Fin d → ℝ) (m : ℝ)
    (hsum : ∀ π, ∑ j, y π j = d * m) : avgL (fun ℓ : Letter d => y ℓ.1 ℓ.2) = m := by
  rw [tf_avgL_letter hd]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  push_cast
  field_simp

theorem tf_avg_E (hd : 2 ≤ d) (y : Equiv.Perm (Fin d) → Fin d → ℝ) (m : ℝ)
    (hsum : ∀ π, ∑ j, y π j = d * m) : avgL (tfE y m) = 0 := by
  have e : tfE y m = fun ℓ => y ℓ.1 ℓ.2 + (-1) * (fun _ : Letter d => m) ℓ := by
    funext ℓ; simp [tfE]; ring
  rw [e, am_avgL_add, am_avgL_smul, am_avgL_const hd, tf_avg_y hd y m hsum]; ring

theorem tf_avg_pos (hd : 2 ≤ d) : avgL (fun ℓ : Letter d => ((ℓ.2 : ℕ) : ℝ)) = ((d : ℝ) - 1) / 2 := by
  have h := tf_iota_mean hd
  have e : tfIota d = fun ℓ : Letter d => ((ℓ.2 : ℕ) : ℝ) + (-1) * (fun _ => ((d : ℝ) - 1) / 2) ℓ := by
    funext ℓ; simp [tfIota]; ring
  rw [e, am_avgL_add, am_avgL_smul, am_avgL_const hd] at h
  linarith

theorem tf_avg_S (hd : 2 ≤ d) (y : Equiv.Perm (Fin d) → Fin d → ℝ) (m : ℝ) :
    avgL (tfS y m) = avgL (fun ℓ : Letter d => ∑ j ∈ univ.filter (fun j => j < ℓ.2), y ℓ.1 j) -
      ((d : ℝ) - 1) * m / 2 := by
  have e : tfS y m = fun ℓ : Letter d => (∑ j ∈ univ.filter (fun j => j < ℓ.2), y ℓ.1 j) +
      (-m) * ((ℓ.2 : ℕ) : ℝ) := by
    funext ℓ
    simp only [tfS, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, tf_card_lt]
    ring
  rw [e, am_avgL_add, am_avgL_smul, tf_avg_pos hd]; ring

theorem tf_avg_L (hd : 2 ≤ d) (y : Equiv.Perm (Fin d) → Fin d → ℝ) (m : ℝ)
    (hsum : ∀ π, ∑ j, y π j = d * m) (plus : Bool) :
    avgL (tfL y m plus) = (if plus then 1 else -1) *
      (avgL (fun ℓ : Letter d => ∑ j ∈ univ.filter (fun j => j < ℓ.2), y ℓ.1 j) -
        ((d : ℝ) - 1) * m / 2) := by
  rw [← tf_avg_S hd]
  have hE := tf_avg_E hd y m hsum
  cases plus
  · have e : tfL y m false = fun ℓ => (-1) * tfS y m ℓ + ((-1) + (3 - (d : ℝ)) / 4) * tfE y m ℓ := by
      funext ℓ; simp [tfL]; ring
    rw [e, am_avgL_add, am_avgL_smul, am_avgL_smul, hE]; simp
  · have e : tfL y m true = fun ℓ => tfS y m ℓ + (3 - (d : ℝ)) / 4 * tfE y m ℓ := by
      funext ℓ; simp [tfL]
    rw [e, am_avgL_add, am_avgL_smul, hE]; simp

theorem tf_abs_L (hd : 2 ≤ d) (y : Equiv.Perm (Fin d) → Fin d → ℝ) (m : ℝ) (plus : Bool)
    (ℓ : Letter d) : |tfL y m plus ℓ| ≤ 2 * d * ∑ j, |y ℓ.1 j - m| := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set A := ∑ j, |y ℓ.1 j - m| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hS : |tfS y m ℓ| ≤ A := by
    unfold tfS
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => abs_nonneg _)
  have hE : |tfE y m ℓ| ≤ A := by
    unfold tfE
    exact Finset.single_le_sum (f := fun j => |y ℓ.1 j - m|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ ℓ.2)
  have hh : |(3 - (d : ℝ)) / 4| ≤ d := by
    rw [abs_le]; constructor <;> linarith
  have hhE : |(3 - (d : ℝ)) / 4 * tfE y m ℓ| ≤ d * A := by
    rw [abs_mul]; exact mul_le_mul hh hE (abs_nonneg _) (by linarith)
  unfold tfL
  cases plus
  · simp only [Bool.false_eq_true, if_false]
    have t1 := abs_add_le (-tfS y m ℓ - tfE y m ℓ) ((3 - (d : ℝ)) / 4 * tfE y m ℓ)
    have t2 := abs_sub (-tfS y m ℓ) (tfE y m ℓ)
    rw [abs_neg] at t2
    nlinarith
  · simp only [if_true]
    have t1 := abs_add_le (tfS y m ℓ) ((3 - (d : ℝ)) / 4 * tfE y m ℓ)
    nlinarith

theorem tf_avg_sumsq (hd : 2 ≤ d) (y : Equiv.Perm (Fin d) → Fin d → ℝ) (m : ℝ) :
    avgL (fun ℓ : Letter d => ∑ j, (y ℓ.1 j - m) ^ 2) = d * avgL (fun ℓ => tfE y m ℓ ^ 2) := by
  have e2 : avgL (fun ℓ => tfE y m ℓ ^ 2) =
      (((d.factorial * d : ℕ) : ℝ))⁻¹ * ∑ π, ∑ i, (y π i - m) ^ 2 :=
    tf_avgL_letter hd (fun π i => (y π i - m) ^ 2)
  rw [tf_avgL_letter hd (fun π _ => ∑ j, (y π j - m) ^ 2), e2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]; ring

theorem tf_avg_L2 (hd : 2 ≤ d) (y : Equiv.Perm (Fin d) → Fin d → ℝ) (m : ℝ) (plus : Bool) :
    avgL (fun ℓ => tfL y m plus ℓ ^ 2) ≤ 4 * (d : ℝ) ^ 4 * avgL (fun ℓ => tfE y m ℓ ^ 2) := by
  have hD : (0 : ℝ) ≤ d := by positivity
  have hpt : ∀ ℓ : Letter d, tfL y m plus ℓ ^ 2 ≤ 4 * (d : ℝ) ^ 3 * ∑ j, (y ℓ.1 j - m) ^ 2 := by
    intro ℓ
    have h1 := tf_abs_L hd y m plus ℓ
    have h2 : tfL y m plus ℓ ^ 2 ≤ (2 * d * ∑ j, |y ℓ.1 j - m|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (∑ j, |y ℓ.1 j - m|) ^ 2 ≤ (d : ℝ) * ∑ j, (y ℓ.1 j - m) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
        (f := fun j => |y ℓ.1 j - m|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at this
      exact this
    have e : (2 * (d : ℝ) * ∑ j, |y ℓ.1 j - m|) ^ 2 = 4 * (d : ℝ) ^ 2 * (∑ j, |y ℓ.1 j - m|) ^ 2 := by
      ring
    rw [e] at h2
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 2)
    nlinarith
  refine le_trans (am_avgL_mono hpt) (le_of_eq ?_)
  rw [am_avgL_smul, tf_avg_sumsq hd]; ring

/-! ## Moments of `W^±` -/

theorem tf_dpow (hd : 2 ≤ d) {a b : ℕ} (hab : a ≤ b) : (d : ℝ) ^ a ≤ (d : ℝ) ^ b :=
  pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ d)) hab

/-- Standing hypotheses on the row: order-independent sum, entries of size `≤ δ`. -/
structure TfRow (y : Equiv.Perm (Fin d) → Fin d → ℝ) (m δ : ℝ) : Prop where
  sum : ∀ π, ∑ j, y π j = d * m
  small : ∀ π j, |y π j| ≤ δ
  δpos : 0 < δ
  δle : δ ≤ 1 / (16 * (d : ℝ) ^ 2)

theorem TfRow.m_le (hd : 2 ≤ d) {y : Equiv.Perm (Fin d) → Fin d → ℝ} {m δ : ℝ} (h : TfRow y m δ) :
    |m| ≤ δ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 : |(d : ℝ) * m| ≤ d * δ := by
    rw [← h.sum 1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |y 1 j| ≤ ∑ _j : Fin d, δ := Finset.sum_le_sum fun j _ => h.small 1 j
      _ = d * δ := by simp
  rw [abs_mul, abs_of_pos hd0] at h1
  exact le_of_mul_le_mul_left h1 hd0

theorem TfRow.δ_small (hd : 2 ≤ d) {y : Equiv.Perm (Fin d) → Fin d → ℝ} {m δ : ℝ}
    (h : TfRow y m δ) : 2 * δ ≤ 1 / (8 * (d : ℝ) ^ 2) ∧ δ ≤ 1 / 32 ∧ (d : ℝ) * δ ≤ 1 / 32 := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < 16 * (d : ℝ) ^ 2 := by positivity
  have h1 := h.δle
  rw [le_div_iff₀ hpos] at h1
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · nlinarith [h.δpos]
  · nlinarith [h.δpos]

theorem TfRow.e_le (hd : 2 ≤ d) {y : Equiv.Perm (Fin d) → Fin d → ℝ} {m δ : ℝ} (h : TfRow y m δ)
    (π : Equiv.Perm (Fin d)) (j : Fin d) : |y π j - m| ≤ 2 * δ := by
  have := abs_sub (y π j) m
  have := h.small π j
  have := h.m_le hd
  linarith

theorem TfRow.rho_le (hd : 2 ≤ d) {y : Equiv.Perm (Fin d) → Fin d → ℝ} {m δ : ℝ} (h : TfRow y m δ)
    (ℓ : Letter d) : |tfRho y m ℓ| ≤ 3 * (d : ℝ) ^ 2 * (|m| * |tfE y m ℓ| + tfE y m ℓ ^ 2) := by
  obtain ⟨h1, -, -⟩ := h.δ_small hd
  have hm : |m| ≤ 1 / (8 * (d : ℝ) ^ 2) := by have := h.m_le hd; have := h.δpos; linarith
  have he : |tfE y m ℓ| ≤ 1 / (8 * (d : ℝ) ^ 2) := le_trans (h.e_le hd ℓ.1 ℓ.2) h1
  have e : tfRho y m ℓ = tfh d (m + tfE y m ℓ) - tfh d m - (3 - (d : ℝ)) / 4 * tfE y m ℓ := by
    unfold tfRho tfE; congr 2; ring_nf
  rw [e]
  exact tf_h_expand hd hm he

theorem TfRow.v_le (hd : 2 ≤ d) {y : Equiv.Perm (Fin d) → Fin d → ℝ} {m δ : ℝ} (h : TfRow y m δ) :
    avgL (fun ℓ => tfE y m ℓ ^ 2) ≤ 1 := by
  obtain ⟨-, h2, -⟩ := h.δ_small hd
  have hpt : ∀ ℓ : Letter d, tfE y m ℓ ^ 2 ≤ 1 := by
    intro ℓ
    have h1 := h.e_le hd ℓ.1 ℓ.2
    have : |tfE y m ℓ| ≤ 1 := by unfold tfE; have := h.δpos; linarith
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rwa [sq_abs, one_pow] at this
  calc _ ≤ avgL (fun _ : Letter d => (1 : ℝ)) := am_avgL_mono hpt
    _ = 1 := am_avgL_const hd 1

theorem TfRow.avg_abs_rho (hd : 2 ≤ d) {y : Equiv.Perm (Fin d) → Fin d → ℝ} {m δ : ℝ}
    (h : TfRow y m δ) :
    avgL (fun ℓ => |tfRho y m ℓ|) ≤ 3 * (d : ℝ) ^ 2 *
      (|m| * Real.sqrt (avgL (fun ℓ => tfE y m ℓ ^ 2)) + avgL (fun ℓ => tfE y m ℓ ^ 2)) := by
  have e : avgL (fun ℓ => 3 * (d : ℝ) ^ 2 * (|m| * |tfE y m ℓ| + tfE y m ℓ ^ 2)) =
      3 * (d : ℝ) ^ 2 * (|m| * avgL (fun ℓ => |tfE y m ℓ|) + avgL (fun ℓ => tfE y m ℓ ^ 2)) := by
    rw [am_avgL_smul, am_avgL_add, am_avgL_smul]
  refine le_trans (am_avgL_mono fun ℓ => h.rho_le hd ℓ) ?_
  rw [e]
  have h1 := tf_avgL_abs_le hd (tfE y m)
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg m)
  have h3 : 0 ≤ 3 * (d : ℝ) ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h3

theorem TfRow.avg_sq_rho (hd : 2 ≤ d) {y : Equiv.Perm (Fin d) → Fin d → ℝ} {m δ : ℝ}
    (h : TfRow y m δ) :
    avgL (fun ℓ => tfRho y m ℓ ^ 2) ≤ 9 * (d : ℝ) ^ 4 * avgL (fun ℓ => tfE y m ℓ ^ 2) := by
  obtain ⟨-, h2, -⟩ := h.δ_small hd
  have hpt : ∀ ℓ : Letter d, tfRho y m ℓ ^ 2 ≤ 9 * (d : ℝ) ^ 4 * tfE y m ℓ ^ 2 := by
    intro ℓ
    have hr := h.rho_le hd ℓ
    have hm := h.m_le hd
    have he := h.e_le hd ℓ.1 ℓ.2
    have he' : |tfE y m ℓ| ≤ 2 * δ := he
    have hδ := h.δpos
    have hsum : |m| + |tfE y m ℓ| ≤ 1 := by linarith
    have e : |m| * |tfE y m ℓ| + tfE y m ℓ ^ 2 = (|m| + |tfE y m ℓ|) * |tfE y m ℓ| := by
      rw [← sq_abs (tfE y m ℓ)]; ring
    have hb : |tfRho y m ℓ| ≤ 3 * (d : ℝ) ^ 2 * |tfE y m ℓ| := by
      rw [e] at hr
      have : (|m| + |tfE y m ℓ|) * |tfE y m ℓ| ≤ |tfE y m ℓ| :=
        mul_le_of_le_one_left (abs_nonneg _) hsum
      have h0 : 0 ≤ 3 * (d : ℝ) ^ 2 := by positivity
      nlinarith
    have := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs, mul_pow, sq_abs] at this
    have e2 : (3 * (d : ℝ) ^ 2) ^ 2 = 9 * (d : ℝ) ^ 4 := by ring
    rw [e2] at this
    exact this
  refine le_trans (am_avgL_mono hpt) (le_of_eq ?_)
  rw [am_avgL_smul]

theorem TfRow.alpha_le (hd : 2 ≤ d) {y : Equiv.Perm (Fin d) → Fin d → ℝ} {m δ : ℝ}
    (h : TfRow y m δ) : |tfAlpha d m| ≤ 11 * (d : ℝ) ^ 3 * m ^ 2 ∧
      |tfAlpha d m + ((d : ℝ) ^ 2 - 1) * m ^ 2 / 8| ≤ 10 * (d : ℝ) ^ 3 * |m| ^ 3 := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm := h.m_le hd
  obtain ⟨-, h2, -⟩ := h.δ_small hd
  have hm1 : |m| ≤ 1 := by have := h.δpos; linarith
  have hm4 : |m| ≤ 1 / (4 * d) := by
    have h3 := h.δle
    have : 1 / (16 * (d : ℝ) ^ 2) ≤ 1 / (4 * d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hα := tf_alpha_expand hd hm4
  refine ⟨?_, hα⟩
  have h3 : |m| ^ 3 ≤ m ^ 2 := by
    rw [pow_succ', ← sq_abs m]; exact mul_le_of_le_one_left (sq_nonneg _) hm1
  have hd3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
  have h4 : |((d : ℝ) ^ 2 - 1) * m ^ 2 / 8| ≤ (d : ℝ) ^ 3 * m ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg m), abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1)]
    have := sq_nonneg m
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    nlinarith
  have t := abs_sub (tfAlpha d m + ((d : ℝ) ^ 2 - 1) * m ^ 2 / 8) (((d : ℝ) ^ 2 - 1) * m ^ 2 / 8)
  rw [add_sub_cancel_right] at t
  have h5 : 10 * (d : ℝ) ^ 3 * |m| ^ 3 ≤ 10 * (d : ℝ) ^ 3 * m ^ 2 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

theorem TfRow.W_mean (hd : 2 ≤ d) {y : Equiv.Perm (Fin d) → Fin d → ℝ} {m δ : ℝ}
    (h : TfRow y m δ) (plus : Bool) :
    |avgL (tfW y m plus) - (if plus then 1 else -1) *
        (avgL (fun ℓ : Letter d => ∑ j ∈ univ.filter (fun j => j < ℓ.2), y ℓ.1 j) -
          ((d : ℝ) - 1) * m / 2) + ((d : ℝ) ^ 2 - 1) * m ^ 2 / 8| ≤
      400 * (d : ℝ) ^ 6 * (|m| ^ 3 + |m| * Real.sqrt (avgL (fun ℓ => tfE y m ℓ ^ 2)) +
        avgL (fun ℓ => tfE y m ℓ ^ 2)) := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have e : avgL (tfW y m plus) = tfAlpha d m + avgL (tfL y m plus) + avgL (tfRho y m) := by
    have : tfW y m plus = fun ℓ => tfAlpha d m + tfL y m plus ℓ + tfRho y m ℓ := rfl
    rw [this, am_avgL_add, am_avgL_add, am_avgL_const hd]
  rw [e, tf_avg_L hd y m h.sum]
  set v := avgL (fun ℓ => tfE y m ℓ ^ 2)
  have hα := (h.alpha_le hd).2
  have hρ : |avgL (tfRho y m)| ≤ 3 * (d : ℝ) ^ 2 * (|m| * Real.sqrt v + v) :=
    le_trans (tf_abs_avgL_le _) (h.avg_abs_rho hd)
  have t := abs_add_le (tfAlpha d m + ((d : ℝ) ^ 2 - 1) * m ^ 2 / 8) (avgL (tfRho y m))
  have e2 : tfAlpha d m + avgL (tfL y m plus) + avgL (tfRho y m) - avgL (tfL y m plus) +
      ((d : ℝ) ^ 2 - 1) * m ^ 2 / 8 = (tfAlpha d m + ((d : ℝ) ^ 2 - 1) * m ^ 2 / 8) +
        avgL (tfRho y m) := by ring
  have hv0 : 0 ≤ v := am_avgL_nonneg fun ℓ => sq_nonneg _
  have hsv : 0 ≤ |m| * Real.sqrt v := mul_nonneg (abs_nonneg m) (Real.sqrt_nonneg v)
  have hm3 : 0 ≤ |m| ^ 3 := by positivity
  have hK1 : 10 * (d : ℝ) ^ 3 ≤ 400 * (d : ℝ) ^ 6 := by
    have := tf_dpow hd (show 3 ≤ 6 by norm_num); have : 0 ≤ (d : ℝ) ^ 3 := by positivity
    linarith
  have hK2 : 3 * (d : ℝ) ^ 2 ≤ 400 * (d : ℝ) ^ 6 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < d) 2]
  have avgLtf : avgL (tfL y m plus) = (if plus then 1 else -1) *
      (avgL (fun ℓ : Letter d => ∑ j ∈ univ.filter (fun j => j < ℓ.2), y ℓ.1 j) -
        ((d : ℝ) - 1) * m / 2) := tf_avg_L hd y m h.sum plus
  rw [← avgLtf, e2]
  have a1 := mul_le_mul_of_nonneg_right hK1 hm3
  have a2 := mul_le_mul_of_nonneg_right hK2 (add_nonneg hsv hv0)
  nlinarith

theorem TfRow.W_sq (hd : 2 ≤ d) {y : Equiv.Perm (Fin d) → Fin d → ℝ} {m δ : ℝ}
    (h : TfRow y m δ) (plus : Bool) :
    avgL (fun ℓ => tfW y m plus ℓ ^ 2) ≤
      400 * (d : ℝ) ^ 6 * (m ^ 4 + avgL (fun ℓ => tfE y m ℓ ^ 2)) := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set v := avgL (fun ℓ => tfE y m ℓ ^ 2)
  have hpt : ∀ ℓ : Letter d, tfW y m plus ℓ ^ 2 ≤
      3 * tfAlpha d m ^ 2 + 3 * tfL y m plus ℓ ^ 2 + 3 * tfRho y m ℓ ^ 2 := by
    intro ℓ
    have : tfW y m plus ℓ = tfAlpha d m + tfL y m plus ℓ + tfRho y m ℓ := rfl
    rw [this]
    nlinarith [sq_nonneg (tfAlpha d m - tfL y m plus ℓ), sq_nonneg (tfAlpha d m - tfRho y m ℓ),
      sq_nonneg (tfL y m plus ℓ - tfRho y m ℓ)]
  have e : avgL (fun ℓ => 3 * tfAlpha d m ^ 2 + 3 * tfL y m plus ℓ ^ 2 + 3 * tfRho y m ℓ ^ 2) =
      3 * tfAlpha d m ^ 2 + 3 * avgL (fun ℓ => tfL y m plus ℓ ^ 2) +
        3 * avgL (fun ℓ => tfRho y m ℓ ^ 2) := by
    rw [am_avgL_add, am_avgL_add, am_avgL_const hd, am_avgL_smul, am_avgL_smul]
  have h1 := am_avgL_mono hpt
  rw [e] at h1
  have hL := tf_avg_L2 hd y m plus
  have hR := h.avg_sq_rho hd
  have hα := (h.alpha_le hd).1
  have hα2 : tfAlpha d m ^ 2 ≤ 121 * (d : ℝ) ^ 6 * m ^ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hα 2
    rw [sq_abs] at this
    have e2 : (11 * (d : ℝ) ^ 3 * m ^ 2) ^ 2 = 121 * (d : ℝ) ^ 6 * m ^ 4 := by ring
    linarith
  have hv0 : 0 ≤ v := am_avgL_nonneg fun ℓ => sq_nonneg _
  have hd4 : 39 * (d : ℝ) ^ 4 ≤ 400 * (d : ℝ) ^ 6 := by
    have := tf_dpow hd (show 4 ≤ 6 by norm_num); have : 0 ≤ (d : ℝ) ^ 4 := by positivity
    linarith
  have a1 := mul_le_mul_of_nonneg_right hd4 hv0
  have hm4 : 0 ≤ m ^ 4 := by positivity
  have a2 : 363 * (d : ℝ) ^ 6 * m ^ 4 ≤ 400 * (d : ℝ) ^ 6 * m ^ 4 := by
    have : 0 ≤ (d : ℝ) ^ 6 * m ^ 4 := by positivity
    nlinarith
  nlinarith

theorem TfRow.W_iota (hd : 2 ≤ d) {y : Equiv.Perm (Fin d) → Fin d → ℝ} {m δ : ℝ}
    (h : TfRow y m δ) (plus : Bool) :
    |avgL (fun ℓ => tfIota d ℓ * tfW y m plus ℓ)| ≤
      400 * (d : ℝ) ^ 6 * Real.sqrt (avgL (fun ℓ => tfE y m ℓ ^ 2)) := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set v := avgL (fun ℓ => tfE y m ℓ ^ 2)
  have hv0 : 0 ≤ v := am_avgL_nonneg fun ℓ => sq_nonneg _
  have hv1 : v ≤ 1 := h.v_le hd
  have hsv1 : Real.sqrt v ≤ 1 := by rw [Real.sqrt_le_one]; exact hv1
  have hvs : v ≤ Real.sqrt v := by
    have := Real.sq_sqrt hv0
    nlinarith [Real.sqrt_nonneg v]
  have e : avgL (fun ℓ => tfIota d ℓ * tfW y m plus ℓ) = tfAlpha d m * avgL (tfIota d) +
      avgL (fun ℓ => tfIota d ℓ * tfL y m plus ℓ) + avgL (fun ℓ => tfIota d ℓ * tfRho y m ℓ) := by
    have : (fun ℓ => tfIota d ℓ * tfW y m plus ℓ) = fun ℓ => tfAlpha d m * tfIota d ℓ +
        tfIota d ℓ * tfL y m plus ℓ + tfIota d ℓ * tfRho y m ℓ := by
      funext ℓ; simp only [tfW]; ring
    rw [this, am_avgL_add, am_avgL_add, am_avgL_smul]
  rw [e, tf_iota_mean hd, mul_zero, zero_add]
  -- the linear part
  have hL : |avgL (fun ℓ => tfIota d ℓ * tfL y m plus ℓ)| ≤ 2 * (d : ℝ) ^ 3 * Real.sqrt v := by
    refine le_trans (tf_abs_avgL_le _) ?_
    have hpt : ∀ ℓ, |tfIota d ℓ * tfL y m plus ℓ| ≤ d * |tfL y m plus ℓ| := by
      intro ℓ; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (tf_iota_abs ℓ) (abs_nonneg _)
    refine le_trans (am_avgL_mono hpt) ?_
    rw [am_avgL_smul]
    have h1 := tf_avgL_abs_le hd (tfL y m plus)
    have h2 : Real.sqrt (avgL (fun ℓ => tfL y m plus ℓ ^ 2)) ≤ Real.sqrt (4 * (d : ℝ) ^ 4 * v) :=
      Real.sqrt_le_sqrt (tf_avg_L2 hd y m plus)
    have h3 : Real.sqrt (4 * (d : ℝ) ^ 4 * v) = 2 * (d : ℝ) ^ 2 * Real.sqrt v := by
      rw [Real.sqrt_mul (by positivity), show (4 : ℝ) * (d : ℝ) ^ 4 = (2 * (d : ℝ) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have h4 : (d : ℝ) * avgL (fun ℓ => |tfL y m plus ℓ|) ≤ d * (2 * (d : ℝ) ^ 2 * Real.sqrt v) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  -- the remainder part
  have hR : |avgL (fun ℓ => tfIota d ℓ * tfRho y m ℓ)| ≤ 6 * (d : ℝ) ^ 3 * Real.sqrt v := by
    refine le_trans (tf_abs_avgL_le _) ?_
    have hpt : ∀ ℓ, |tfIota d ℓ * tfRho y m ℓ| ≤ d * |tfRho y m ℓ| := by
      intro ℓ; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (tf_iota_abs ℓ) (abs_nonneg _)
    refine le_trans (am_avgL_mono hpt) ?_
    rw [am_avgL_smul]
    have h1 := h.avg_abs_rho hd
    have hm1 : |m| ≤ 1 := by have := h.m_le hd; obtain ⟨-, h2, -⟩ := h.δ_small hd; linarith
    have h2 : |m| * Real.sqrt v + v ≤ 2 * Real.sqrt v := by
      have := mul_le_mul_of_nonneg_right hm1 (Real.sqrt_nonneg v)
      linarith
    have h3 : avgL (fun ℓ => |tfRho y m ℓ|) ≤ 6 * (d : ℝ) ^ 2 * Real.sqrt v := by
      have h0 : 0 ≤ 3 * (d : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left h2 h0
      linarith
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ d)
    nlinarith
  have t := abs_add_le (avgL (fun ℓ => tfIota d ℓ * tfL y m plus ℓ))
    (avgL (fun ℓ => tfIota d ℓ * tfRho y m ℓ))
  have hK : 8 * (d : ℝ) ^ 3 ≤ 400 * (d : ℝ) ^ 6 := by
    have := tf_dpow hd (show 3 ≤ 6 by norm_num); have : 0 ≤ (d : ℝ) ^ 3 := by positivity
    linarith
  have := mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg v)
  nlinarith

theorem TfRow.W_sup (hd : 2 ≤ d) {y : Equiv.Perm (Fin d) → Fin d → ℝ} {m δ : ℝ}
    (h : TfRow y m δ) (plus : Bool) (ℓ : Letter d) : |tfW y m plus ℓ| ≤ 400 * (d : ℝ) ^ 6 * δ := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ := h.δpos
  obtain ⟨-, h2, -⟩ := h.δ_small hd
  have hm := h.m_le hd
  have hα := (h.alpha_le hd).1
  have hm2 : m ^ 2 ≤ δ := by
    have := pow_le_pow_left₀ (abs_nonneg m) hm 2
    rw [sq_abs] at this
    nlinarith
  have hαδ : |tfAlpha d m| ≤ 11 * (d : ℝ) ^ 3 * δ :=
    le_trans hα (mul_le_mul_of_nonneg_left hm2 (by positivity))
  have hL : |tfL y m plus ℓ| ≤ 4 * (d : ℝ) ^ 2 * δ := by
    refine le_trans (tf_abs_L hd y m plus ℓ) ?_
    have : ∑ j, |y ℓ.1 j - m| ≤ ∑ _j : Fin d, 2 * δ :=
      Finset.sum_le_sum fun j _ => h.e_le hd ℓ.1 j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have h0 : 0 ≤ 2 * (d : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left this h0
    nlinarith
  have hR : |tfRho y m ℓ| ≤ 18 * (d : ℝ) ^ 2 * δ := by
    refine le_trans (h.rho_le hd ℓ) ?_
    have he : |tfE y m ℓ| ≤ 2 * δ := h.e_le hd ℓ.1 ℓ.2
    have he2 : tfE y m ℓ ^ 2 ≤ 4 * δ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) he 2
      rw [sq_abs] at this; nlinarith
    have hme : |m| * |tfE y m ℓ| ≤ δ * (2 * δ) := mul_le_mul hm he (abs_nonneg _) hδ.le
    have hδ1 : δ ≤ 1 := by linarith
    have : |m| * |tfE y m ℓ| + tfE y m ℓ ^ 2 ≤ 6 * δ := by nlinarith
    have h0 : 0 ≤ 3 * (d : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left this h0
    nlinarith
  have t1 := abs_add_le (tfAlpha d m + tfL y m plus ℓ) (tfRho y m ℓ)
  have t2 := abs_add_le (tfAlpha d m) (tfL y m plus ℓ)
  have hW : tfW y m plus ℓ = tfAlpha d m + tfL y m plus ℓ + tfRho y m ℓ := rfl
  have hK : 11 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 2 + 18 * (d : ℝ) ^ 2 ≤ 400 * (d : ℝ) ^ 6 := by
    have a : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
    have b : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 6 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < d) 3]
    nlinarith
  have := mul_le_mul_of_nonneg_right hK hδ.le
  rw [hW]
  nlinarith

/-! ## The tree row -/

namespace DeletionTree

variable {N : ℕ} (T : DeletionTree d N)

/-- `d(1 - z) = D(log(z/q))` at a vertex of vacancy `z > 0`. -/
theorem tf_docc (hd : 2 ≤ d) {z : ℝ} (hz : 0 < z) :
    (d : ℝ) * (1 - z) = tfD d (Real.log (z / qd d)) := by
  have hq := qd_pos hd
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  unfold tfD
  rw [Real.exp_log (div_pos hz hq)]
  unfold qd
  field_simp

/-- `c_+ = h(x)` at a live vertex. -/
theorem tf_cPlus (hd : 2 ≤ d) {t : ℕ} (u : Word d t) (hu : T.live u) :
    T.cPlus u = tfh d (T.xv u) := by
  unfold cPlus tfh occ xv
  rw [tf_docc hd (T.z_pos u hu)]
  ring

theorem tf_cMinus (hd : 2 ≤ d) {t : ℕ} (u : Word d t) (hu : T.live u) :
    T.cMinus u = tfh d (T.xv u) - T.xv u := by
  unfold cMinus tfh occ xv
  rw [tf_docc hd (T.z_pos u hu)]
  ring

theorem tf_xv_child {t : ℕ} (w : Word d t) (ℓ : Letter d) (hℓ : T.live (ext w ℓ)) :
    T.xv (ext w ℓ) = T.xc w ℓ.1 ℓ.2 := by
  unfold xv xc zc
  rw [if_pos hℓ]

theorem tf_log_aStep (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) (π : Equiv.Perm (Fin d))
    (i : Fin d) :
    Real.log (T.aStep w π i) = T.xv w + ∑ j ∈ univ.filter (fun j => j < i), T.xc w π j := by
  have hq := qd_pos hd
  unfold aStep
  rw [Real.log_mul (div_pos (T.z_pos w hw) hq).ne'
    (Finset.prod_pos fun j _ => div_pos (T.zc_pos w π j) hq).ne',
    Real.log_prod (fun j _ => (div_pos (T.zc_pos w π j) hq).ne')]
  rfl

theorem tf_log_Bw (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    Real.log (T.Bw w π i) = ∑ j, T.xc w π j - ∑ j ∈ univ.filter (fun j => j < i), T.xc w π j := by
  have hq := qd_pos hd
  unfold Bw
  rw [Real.log_prod (fun j _ => (div_pos (T.zc_pos w π j) hq).ne')]
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d)) (fun j => j < i)
    (fun j => T.xc w π j)
  have e : (Finset.univ.filter fun j : Fin d => ¬ j < i) = Finset.univ.filter fun j => i ≤ j := by
    ext j; simp
  rw [e] at h
  change ∑ j ∈ univ.filter (fun j => i ≤ j), T.xc w π j = _
  linarith

theorem tf_sum_xc (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) (π : Equiv.Perm (Fin d)) :
    ∑ j, T.xc w π j = d * T.mv w := by
  have h := T.mv_eq hd w hw π
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← h]; field_simp

theorem tf_row (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) {δ : ℝ} (hδ : 0 < δ)
    (hδle : δ ≤ 1 / (16 * (d : ℝ) ^ 2)) (hsmall : ∀ π j, |T.xc w π j| ≤ δ) :
    TfRow (T.xc w) (T.mv w) δ :=
  ⟨T.tf_sum_xc hd w hw, hsmall, hδ, hδle⟩

/-- **`U^+ = ι m + W^+`** on a live row with live children. -/
theorem tf_Uplus (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) (ℓ : Letter d)
    (hℓ : T.live (ext w ℓ)) :
    T.Uplus w ℓ = tfIota d ℓ * T.mv w + tfW (T.xc w) (T.mv w) true ℓ := by
  unfold Uplus
  rw [tf_log_aStep T hd w hw, tf_cPlus T hd _ hℓ, tf_cPlus T hd w hw, tf_xv_child T w ℓ hℓ,
    s1_xv_eq hd T w hw]
  unfold tfW tfL tfRho tfS tfE tfAlpha tfIota
  simp only [if_true, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, tf_card_lt]
  ring

/-- **`U^- = -ι m + W^-`** on a live row with live children. -/
theorem tf_Uminus (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) (ℓ : Letter d)
    (hℓ : T.live (ext w ℓ)) :
    T.Uminus w ℓ = -(tfIota d ℓ * T.mv w) + tfW (T.xc w) (T.mv w) false ℓ := by
  have hs := T.tf_sum_xc hd w hw ℓ.1
  unfold Uminus
  rw [tf_log_Bw T hd w ℓ.1 ℓ.2, tf_cMinus T hd _ hℓ, tf_cMinus T hd w hw, tf_xv_child T w ℓ hℓ,
    s1_xv_eq hd T w hw, hs]
  unfold tfW tfL tfRho tfS tfE tfAlpha tfIota
  simp only [Bool.false_eq_true, if_false, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    tf_card_lt]
  ring

end DeletionTree

end CritFPTAS

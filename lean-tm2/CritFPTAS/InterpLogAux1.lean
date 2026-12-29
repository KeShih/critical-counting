import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Auxiliary lemmas for `CritFPTAS.InterpLog`: the substitution `φ` and its coefficient tables

Source: `proof/pivots.md` §3, last paragraph.  For `h > 0` put `α = 1 - e^{-1/h}` and
`φ(w) = -h log(1 - α w)`.  We record

* the Taylor coefficients `coef h n = h α^n / n` of `φ` (`coef h 0 = 0`), and the coefficient
  table `pw h j m = [w^m] φ(w)^j` (Cauchy powers), which is nonnegative and vanishes for `m < j`;
* `HasSum (fun m => pw h j m * w^m) (φ w ^ j)` for `α ‖w‖ < 1`, and `∑ m, pw h j m = 1`;
* the weights `lam h K j = ∑_{m ≤ K} pw h j m ∈ [0, 1]`, vanishing for `K < j`;
* the tube estimate: for `α ‖w‖ ≤ (1 + α)/2` the value `φ w` lies within `3h` of `[0,1]`.
-/

namespace CritFPTAS.InterpLogAux

open Complex Finset

/-- `α = 1 - e^{-1/h}`. -/
noncomputable def alpha (h : ℝ) : ℝ := 1 - Real.exp (-(1 / h))

lemma alpha_pos {h : ℝ} (hh : 0 < h) : 0 < alpha h := by
  unfold alpha
  have : Real.exp (-(1 / h)) < 1 :=
    Real.exp_lt_one_iff.mpr (by have := one_div_pos.mpr hh; linarith)
  linarith

lemma alpha_lt_one (h : ℝ) : alpha h < 1 := by
  unfold alpha; have := Real.exp_pos (-(1 / h)); linarith

lemma one_sub_alpha (h : ℝ) : 1 - alpha h = Real.exp (-(1 / h)) := by unfold alpha; ring

/-- The circle radius `ρ = (1 + 1/α)/2`, so that `1 < ρ < 1/α` and `α ρ = (1 + α)/2`. -/
noncomputable def rho (h : ℝ) : ℝ := (1 + 1 / alpha h) / 2

lemma one_lt_inv_alpha {h : ℝ} (hh : 0 < h) : 1 < 1 / alpha h := by
  rw [lt_one_div (by norm_num) (alpha_pos hh)]; simpa using alpha_lt_one h

lemma one_lt_rho {h : ℝ} (hh : 0 < h) : 1 < rho h := by
  unfold rho; linarith [one_lt_inv_alpha hh]

lemma rho_pos {h : ℝ} (hh : 0 < h) : 0 < rho h := by linarith [one_lt_rho hh]

lemma rho_lt {h : ℝ} (hh : 0 < h) : rho h < 1 / alpha h := by
  unfold rho; linarith [one_lt_inv_alpha hh]

lemma alpha_mul_rho {h : ℝ} (hh : 0 < h) : alpha h * rho h = (1 + alpha h) / 2 := by
  unfold rho; have := (alpha_pos hh).ne'; field_simp; ring

/-- `φ(w) = -h log(1 - α w)`. -/
noncomputable def phi (h : ℝ) (w : ℂ) : ℂ := -(h : ℂ) * Complex.log (1 - (alpha h : ℂ) * w)

/-- Taylor coefficients of `φ`: `coef h n = h α^n / n` (so `coef h 0 = 0`). -/
noncomputable def coef (h : ℝ) (n : ℕ) : ℝ := h * alpha h ^ n / n

lemma coef_zero (h : ℝ) : coef h 0 = 0 := by simp [coef]

lemma coef_nonneg {h : ℝ} (hh : 0 < h) (n : ℕ) : 0 ≤ coef h n := by
  unfold coef; have := (alpha_pos hh).le; positivity

/-- The coefficient table of the powers of `φ`: `pw h j m = [w^m] φ(w)^j`. -/
noncomputable def pw (h : ℝ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | j + 1, m => ∑ x ∈ antidiagonal m, coef h x.1 * pw h j x.2

lemma pw_zero (h : ℝ) (m : ℕ) : pw h 0 m = if m = 0 then 1 else 0 := rfl

lemma pw_succ (h : ℝ) (j m : ℕ) :
    pw h (j + 1) m = ∑ x ∈ antidiagonal m, coef h x.1 * pw h j x.2 := rfl

lemma pw_nonneg {h : ℝ} (hh : 0 < h) (j m : ℕ) : 0 ≤ pw h j m := by
  induction j generalizing m with
  | zero => simp only [pw_zero]; split_ifs <;> norm_num
  | succ j ih =>
    rw [pw_succ]; exact sum_nonneg fun x _ => mul_nonneg (coef_nonneg hh _) (ih _)

lemma pw_eq_zero_of_lt (h : ℝ) {j m : ℕ} (hjm : m < j) : pw h j m = 0 := by
  induction j generalizing m with
  | zero => omega
  | succ j ih =>
    rw [pw_succ]
    refine sum_eq_zero fun x hx => ?_
    rw [mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.1 with h0 | hpos
    · rw [h0, coef_zero, zero_mul]
    · rw [ih (by omega), mul_zero]

lemma norm_alpha_mul_lt {h : ℝ} (hh : 0 < h) {w : ℂ} (hw : alpha h * ‖w‖ < 1) :
    ‖(alpha h : ℂ) * w‖ < 1 := by
  rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (alpha_pos hh)]

lemma hasSum_phi {h : ℝ} (hh : 0 < h) {w : ℂ} (hw : alpha h * ‖w‖ < 1) :
    HasSum (fun n => (coef h n : ℂ) * w ^ n) (phi h w) := by
  have h1 := (Complex.hasSum_taylorSeries_neg_log (norm_alpha_mul_lt hh hw)).mul_left (h : ℂ)
  have e1 : (fun n : ℕ => (coef h n : ℂ) * w ^ n) =
      fun n : ℕ => (h : ℂ) * (((alpha h : ℂ) * w) ^ n / n) := by
    funext n; simp only [coef]; push_cast; ring
  have e2 : phi h w = (h : ℂ) * -Complex.log (1 - (alpha h : ℂ) * w) := by
    simp only [phi]; ring
  rw [e1, e2]; exact h1

lemma norm_summable_of_hasSum {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {w s : ℂ}
    (hs : HasSum (fun n => (f n : ℂ) * ((‖w‖ : ℝ) : ℂ) ^ n) s) :
    Summable (fun n => ‖(f n : ℂ) * w ^ n‖) := by
  have h1 : Summable (fun n => f n * ‖w‖ ^ n) := by
    rw [← Complex.summable_ofReal]
    convert hs.summable using 2 with n
    push_cast; ring
  convert h1 using 2 with n
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf n)]

lemma hasSum_pw {h : ℝ} (hh : 0 < h) (j : ℕ) {w : ℂ} (hw : alpha h * ‖w‖ < 1) :
    HasSum (fun m => (pw h j m : ℂ) * w ^ m) (phi h w ^ j) := by
  induction j generalizing w with
  | zero =>
    simp only [pow_zero]
    convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
    funext m
    by_cases hm : m = 0 <;> simp [pw_zero, hm]
  | succ j ih =>
    have hw' : alpha h * ‖((‖w‖ : ℝ) : ℂ)‖ < 1 := by simpa using hw
    have hf : Summable (fun n => ‖(coef h n : ℂ) * w ^ n‖) :=
      norm_summable_of_hasSum (coef_nonneg hh) (hasSum_phi hh hw')
    have hg : Summable (fun n => ‖(pw h j n : ℂ) * w ^ n‖) :=
      norm_summable_of_hasSum (pw_nonneg hh j) (ih hw')
    have hprod := (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg,
      (hasSum_phi hh hw).tsum_eq, (ih hw).tsum_eq] at hprod
    rw [pow_succ']
    have e1 : (fun m => (pw h (j + 1) m : ℂ) * w ^ m) = fun m =>
        ∑ kl ∈ antidiagonal m, (coef h kl.1 : ℂ) * w ^ kl.1 * ((pw h j kl.2 : ℂ) * w ^ kl.2) := by
      funext m
      rw [pw_succ]; push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [mem_antidiagonal] at hx
      rw [← hx, pow_add]; ring
    rw [e1]; exact hprod

lemma phi_one {h : ℝ} (hh : 0 < h) : phi h 1 = 1 := by
  unfold phi
  have h1 : (1 : ℂ) - (alpha h : ℂ) * 1 = ((Real.exp (-(1 / h)) : ℝ) : ℂ) := by
    rw [← one_sub_alpha]; push_cast; ring
  rw [h1, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  field_simp

lemma hasSum_pw_one {h : ℝ} (hh : 0 < h) (j : ℕ) : HasSum (pw h j) 1 := by
  have h1 : alpha h * ‖(1 : ℂ)‖ < 1 := by simpa using alpha_lt_one h
  have := hasSum_pw hh j h1
  simp only [one_pow, mul_one, phi_one hh] at this
  exact Complex.hasSum_ofReal.mp (by simpa using this)

/-- The interpolation weights `lam h K j = ∑_{m ≤ K} [w^m] φ(w)^j`. -/
noncomputable def lam (h : ℝ) (K j : ℕ) : ℝ := ∑ m ∈ range (K + 1), pw h j m

lemma lam_nonneg {h : ℝ} (hh : 0 < h) (K j : ℕ) : 0 ≤ lam h K j :=
  sum_nonneg fun m _ => pw_nonneg hh j m

lemma lam_le_one {h : ℝ} (hh : 0 < h) (K j : ℕ) : lam h K j ≤ 1 :=
  sum_le_hasSum _ (fun i _ => pw_nonneg hh j i) (hasSum_pw_one hh j)

lemma lam_eq_zero (h : ℝ) {K j : ℕ} (hKj : K < j) : lam h K j = 0 :=
  sum_eq_zero fun m hm => pw_eq_zero_of_lt h (by rw [mem_range] at hm; omega)

/-- The tube estimate: for `α ‖w‖ ≤ (1 + α)/2`, the point `φ w` lies within `3h` of `[0,1]`. -/
lemma phi_mem_tube {h r : ℝ} (hh : 0 < h) (hr : 3 * h ≤ r) {w : ℂ}
    (hw : alpha h * ‖w‖ ≤ (1 + alpha h) / 2) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ ‖phi h w - (x : ℂ)‖ ≤ r := by
  have ha0 := alpha_pos hh
  have ha1 := alpha_lt_one h
  set a := alpha h with ha
  set z : ℂ := 1 - (a : ℂ) * w with hz
  have hzre : (1 - a) / 2 ≤ z.re := by
    have h1 : ((a : ℂ) * w).re = a * w.re := by simp
    have h2 : w.re ≤ ‖w‖ := Complex.re_le_norm w
    simp only [hz, sub_re, one_re, h1]
    nlinarith
  have hznorm : ‖z‖ ≤ 2 := by
    calc ‖z‖ ≤ ‖(1 : ℂ)‖ + ‖(a : ℂ) * w‖ := norm_sub_le _ _
      _ = 1 + a * ‖w‖ := by
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      _ ≤ 2 := by linarith
  have hzlow : Real.exp (-(1 / h)) / 2 ≤ ‖z‖ := by
    rw [← one_sub_alpha]; exact hzre.trans (Complex.re_le_norm z)
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzlow
  have hre : (phi h w).re = -h * Real.log ‖z‖ := by
    simp [phi, hz, Complex.log_re, ← ha]
  have him : (phi h w).im = -h * Complex.arg z := by
    simp [phi, hz, Complex.log_im, ← ha]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hup : Real.log ‖z‖ ≤ Real.log 2 := Real.log_le_log hzpos hznorm
  have hlow : -(1 / h) - Real.log 2 ≤ Real.log ‖z‖ := by
    have := Real.log_le_log (by positivity) hzlow
    rwa [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at this
  have hre_lo : -(h * Real.log 2) ≤ (phi h w).re := by rw [hre]; nlinarith
  have hre_hi : (phi h w).re ≤ 1 + h * Real.log 2 := by
    rw [hre]
    have : h * (-(1 / h)) = -1 := by field_simp
    nlinarith
  have harg : |Complex.arg z| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have him_le : |(phi h w).im| ≤ h * (Real.pi / 2) := by
    rw [him, abs_mul, abs_neg, abs_of_pos hh]; exact mul_le_mul_of_nonneg_left harg hh.le
  refine ⟨max 0 (min 1 (phi h w).re), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _), ?_⟩
  have hx : |(phi h w).re - max 0 (min 1 (phi h w).re)| ≤ h * Real.log 2 := by
    rcases le_total (phi h w).re 0 with h0 | h0
    · rw [max_eq_left (le_trans (min_le_right _ _) h0), abs_of_nonpos (by linarith)]; linarith
    · rcases le_total (phi h w).re 1 with h1 | h1
      · rw [min_eq_right h1, max_eq_right h0, sub_self, abs_zero]; positivity
      · rw [min_eq_left h1, max_eq_right zero_le_one, abs_of_nonneg (by linarith)]; linarith
  calc ‖phi h w - ((max 0 (min 1 (phi h w).re) : ℝ) : ℂ)‖
      ≤ |(phi h w - ((max 0 (min 1 (phi h w).re) : ℝ) : ℂ)).re| +
        |(phi h w - ((max 0 (min 1 (phi h w).re) : ℝ) : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |(phi h w).re - max 0 (min 1 (phi h w).re)| + |(phi h w).im| := by simp
    _ ≤ h * Real.log 2 + h * (Real.pi / 2) := add_le_add hx him_le
    _ ≤ r := by have := Real.pi_le_four; nlinarith

end CritFPTAS.InterpLogAux

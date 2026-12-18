import CriticalCounting.Walks.Prop31.Predict.Predict
import CriticalCounting.Walks.Prop31.Geom.PathBound

/-!
# Walks Prop 3.1, lane L18 (Final): elementary inequalities for the parameter choices

Blueprint B4 §0 ("`P` = a positive polynomial in `L` with fixed exponent"; `L ≥ C + log(n+2)`,
so `n + 2 ≤ e^L`, `ℓ(n) ≤ L`, `log₂ n ≤ 2L`) and the bookkeeping of B4.4 ("terms `δ` summed over
lengths, indices and word types cost `e^{O(L)} δ`").

## Contents
* `card_add_two_le_exp`, `log2_le`, `lev_le_two_log`: `n + 2 ≤ e^L`, `log₂ n ≤ 2L`, `lev x ≤ 2 log x`.
* `pow_le_fact_exp`: `L^K ≤ K! e^L`.
* `half_pow_le`: `(1/2)^k ≤ e^{-k/2}`.
* `exp_tiny`: for fixed `C, b, c` and all large `L`, `C e^{bL + cL²} ≤ e^{L⁴}`.
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

lemma card_add_two_le_exp {n : ℕ} {L : ℝ} (h : log ((n : ℝ) + 2) ≤ L) : (n : ℝ) + 2 ≤ exp L := by
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  calc (n : ℝ) + 2 = exp (log ((n : ℝ) + 2)) := (exp_log hpos).symm
    _ ≤ exp L := exp_le_exp.2 h

lemma log_two_ge_half : (1 / 2 : ℝ) ≤ log 2 := by
  have := Real.log_two_gt_d9; linarith

/-- `log₂ n ≤ 2L`. -/
lemma log2_le {n : ℕ} {L : ℝ} (h : log ((n : ℝ) + 2) ≤ L) : (Nat.log 2 n : ℝ) ≤ 2 * L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.log_zero_right, Nat.cast_zero]
    have : 0 ≤ log ((0 : ℕ) + (2 : ℝ)) := log_nonneg (by norm_num)
    linarith
  have h1 : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by
    have := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    exact_mod_cast this
  have h2 : (Nat.log 2 n : ℝ) * log 2 ≤ log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h1
  have h3 : log n ≤ log ((n : ℝ) + 2) := Real.log_le_log (by exact_mod_cast hn) (by linarith)
  have h4 := log_two_ge_half
  have h5 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  nlinarith

/-- `lev x ≤ 2 log x` for `x ≥ 1`. -/
lemma lev_le_two_log {x : ℝ} (hx : 1 ≤ x) : (Predict.FinFilt.lev x : ℝ) ≤ 2 * log x := by
  have h := Predict.FinFilt.two_pow_lev_le hx
  have h2 : (Predict.FinFilt.lev x : ℝ) * log 2 ≤ log x := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h
  have h4 := log_two_ge_half
  have h5 : (0 : ℝ) ≤ Predict.FinFilt.lev x := Nat.cast_nonneg _
  have h6 : 0 ≤ log x := log_nonneg hx
  nlinarith

/-- `L^K ≤ K! e^L`. -/
lemma pow_le_fact_exp {L : ℝ} (hL : 0 ≤ L) (K : ℕ) : L ^ K ≤ (K.factorial : ℝ) * exp L := by
  have h := Real.pow_div_factorial_le_exp (x := L) hL K
  have hf : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  rw [div_le_iff₀ hf] at h
  linarith

/-- `(1/2)^k ≤ e^{-k/2}`. -/
lemma half_pow_le (k : ℕ) : (1 / 2 : ℝ) ^ k ≤ exp (-(k / 2)) := by
  have h : (1 / 2 : ℝ) = exp (-log 2) := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  rw [h, ← exp_nat_mul]
  apply exp_le_exp.2
  have := log_two_ge_half
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **Tiny terms.** For fixed `C, b, c ≥ 0`: `C e^{bL + cL²} ≤ e^{L⁴}` for `L ≥ 1 + C + b + c`. -/
lemma exp_tiny {C b c : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (hc : 0 ≤ c) {L : ℝ}
    (hL : 1 + C + b + c ≤ L) : C * exp (b * L + c * L ^ 2) ≤ exp (L ^ 4) := by
  have hL1 : 1 ≤ L := by linarith
  have hC' : C ≤ exp L := by have := add_one_le_exp L; linarith
  have hexp : C * exp (b * L + c * L ^ 2) ≤ exp (L + b * L + c * L ^ 2) := by
    rw [show L + b * L + c * L ^ 2 = L + (b * L + c * L ^ 2) by ring, exp_add L]
    exact mul_le_mul_of_nonneg_right hC' (exp_pos (b * L + c * L ^ 2)).le
  refine hexp.trans (exp_le_exp.2 ?_)
  -- `L + bL + cL² ≤ L · L³ = L⁴` since `1 + b + c ≤ L` and `L ≤ L³`
  have h3 : L ≤ L ^ 3 := by nlinarith
  have h2 : L ^ 2 ≤ L ^ 3 := by nlinarith
  have hb' : b * L ≤ b * L ^ 3 := mul_le_mul_of_nonneg_left h3 hb
  have hc' : c * L ^ 2 ≤ c * L ^ 3 := mul_le_mul_of_nonneg_left h2 hc
  have hL3 : 0 ≤ L ^ 3 := by positivity
  have : (1 + b + c) * L ^ 3 ≤ L * L ^ 3 := mul_le_mul_of_nonneg_right (by linarith) hL3
  nlinarith

/-- **Polynomial times `e^{bL}` against `e^{L²}`**: for `c, b ≥ 0`,
`c L^k e^{bL} ≤ e^{L²}` once `L ≥ 2 + b + c·k!`. -/
lemma poly_exp_le_exp_sq {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (k : ℕ) {L : ℝ}
    (hL : 2 + b + c * (k.factorial : ℝ) ≤ L) : c * L ^ k * exp (b * L) ≤ exp (L ^ 2) := by
  have hf : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
  have hcf : 0 ≤ c * (k.factorial : ℝ) := mul_nonneg hc hf
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have h1 := pow_le_fact_exp hL0 k
  have h2 : c * L ^ k ≤ c * (k.factorial : ℝ) * exp L := by
    calc c * L ^ k ≤ c * ((k.factorial : ℝ) * exp L) := mul_le_mul_of_nonneg_left h1 hc
      _ = _ := by ring
  have h3 : c * (k.factorial : ℝ) ≤ exp L := by
    have := add_one_le_exp L; linarith
  calc c * L ^ k * exp (b * L) ≤ c * (k.factorial : ℝ) * exp L * exp (b * L) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ ≤ exp L * exp L * exp (b * L) := by
        gcongr
    _ = exp ((2 + b) * L) := by rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ exp (L ^ 2) := by
        apply exp_le_exp.2
        have : 2 + b ≤ L := by linarith
        nlinarith

/-- **Tiny terms against `e^{-L²}`.** -/
lemma tiny_sq {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (k : ℕ) {L : ℝ}
    (hL : 2 + b + c * (k.factorial : ℝ) ≤ L) : c * L ^ k * exp (b * L) * exp (-(L ^ 2)) ≤ 1 := by
  have h := poly_exp_le_exp_sq hc hb k hL
  have he : exp (L ^ 2) * exp (-(L ^ 2)) = 1 := by rw [← exp_add]; simp
  calc c * L ^ k * exp (b * L) * exp (-(L ^ 2)) ≤ exp (L ^ 2) * exp (-(L ^ 2)) :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = 1 := he

lemma exp_neg_four_le {L : ℝ} (hL : 1 ≤ L) : exp (-(L ^ 4)) ≤ exp (-(L ^ 2)) := by
  apply exp_le_exp.2
  have : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  linarith

end CriticalCounting.Walks.Prop31.Final

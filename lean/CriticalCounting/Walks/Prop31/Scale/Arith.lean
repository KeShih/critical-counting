import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Walks/Prop31/Scale/Arith: the numerical inequalities of the one-scale argument (B1 S14–S16)

Blueprint `B1-sec4.md` §1.7 (constants), S14(b) ("taking a sufficiently large polynomial `k`
makes the squared tail above `k` at most `e^{-10L}`"), S15(8) (choice of `r`), S16 (final sum).

All statements are elementary real inequalities with explicit constants:
* `pow34_le`: `(3/4)^{4N} ≤ e^{-N}` (uses `e < 3`).
* `restore_arith`: `2 M² · 2 (3/4)^{⌊r/4⌋} ≤ e^{-10L}` for `M ≤ (2m+1)^k`, `2m+1 ≤ e^{L+1}`,
  `r = 16 (10L + 2k(L+1) + 2)`.
* `swap_arith`: `(L/k)^L 2^{-L} 4^L (P₄^L + binom(m,L) 4^L e^{-L⁴}) ≤ 2 e^{-11L}` for
  `k ≥ max(L, 2e^{11} L P₄)`, `m ≤ e^L`, `L ≥ 4`.
* `final_arith`: `2(mN+2) e^{-L²} + 4 e^{-L⁴} + 4 e^{-10L} ≤ e^{-5L}` for `mN + 2 ≤ (d+2) e^{2L}`
  and `L ≥ 8 + log(6(d+2))`, `L ≥ 4`.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Scale

open Real

lemma two_le_exp_one : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]

lemma exp_le_of_log {a x y : ℝ} (ha : 0 < a) (h : log a + x ≤ y) : a * exp x ≤ exp y := by
  rw [← exp_log ha, ← exp_add]; exact exp_le_exp.2 h

lemma pow34_le (N : ℕ) : (3 / 4 : ℝ) ^ (4 * N) ≤ exp (-(N : ℝ)) := by
  have h1 : (3 / 4 : ℝ) ^ 4 ≤ exp (-1) := by
    rw [exp_neg]
    have h3 := exp_one_lt_three
    have : (1 / 3 : ℝ) ≤ (exp 1)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (exp_pos 1) h3.le
    linarith [show (3 / 4 : ℝ) ^ 4 = 81 / 256 by norm_num]
  rw [pow_mul, show -(N : ℝ) = (N : ℝ) * (-1) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) h1 N

lemma exp_two_ge_four : (4 : ℝ) ≤ exp 2 := by
  have := two_le_exp_one
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith

lemma two_m_le {n m : ℕ} {L : ℝ} (hn : (n : ℝ) + 2 ≤ exp L) (hm : m ≤ n) :
    (2 * m + 1 : ℝ) ≤ exp (L + 1) := by
  have : (m : ℝ) ≤ n := by exact_mod_cast hm
  rw [exp_add]
  have := two_le_exp_one
  have := exp_pos L
  nlinarith

/-- The restoring-legality term. -/
lemma restore_arith {m k L : ℕ} {M : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ (2 * m + 1) ^ k)
    (hm : (2 * m + 1 : ℝ) ≤ exp ((L : ℝ) + 1)) :
    2 * (M ^ 2 * (2 * (3 / 4 : ℝ) ^ (16 * (10 * L + 2 * k * (L + 1) + 2) / 4))) ≤
      exp (-(10 * (L : ℝ))) := by
  set R0 := 10 * L + 2 * k * (L + 1) + 2
  have hr : 16 * R0 / 4 = 4 * R0 := by omega
  rw [hr]
  have h34 := pow34_le R0
  have hM2 : M ^ 2 ≤ exp (2 * k * ((L : ℝ) + 1)) := by
    have h1 : M ^ 2 ≤ ((2 * m + 1 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hM0 hM 2
    have h2 : ((2 * m + 1 : ℝ) ^ k) ^ 2 ≤ (exp ((L : ℝ) + 1) ^ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hm k) 2
    have h3 : (exp ((L : ℝ) + 1) ^ k) ^ 2 = exp (2 * k * ((L : ℝ) + 1)) := by
      rw [← exp_nat_mul, ← exp_nat_mul]; congr 1; push_cast; ring
    linarith
  have hR0 : (R0 : ℝ) = 10 * L + 2 * k * (L + 1) + 2 := by simp only [R0]; push_cast; ring
  calc 2 * (M ^ 2 * (2 * (3 / 4 : ℝ) ^ (4 * R0)))
      ≤ 2 * (exp (2 * k * ((L : ℝ) + 1)) * (2 * exp (-(R0 : ℝ)))) := by
        gcongr
    _ = 4 * exp (-(10 * (L : ℝ)) - 2) := by
        rw [hR0, show ∀ a b : ℝ, 2 * (exp a * (2 * exp b)) = 4 * (exp a * exp b) by
          intro a b; ring, ← exp_add]
        congr 2; ring
    _ ≤ exp (-(10 * (L : ℝ))) := by
        rw [sub_eq_add_neg, exp_add, exp_neg 2]
        have h4 := exp_two_ge_four
        have hp := exp_pos (-(10 * (L : ℝ)))
        have : 4 * (exp 2)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (exp_pos 2)]; exact h4
        nlinarith

/-- The replacement term. -/
lemma swap_arith {L k m : ℕ} (hL : 4 ≤ L) (hkL : L ≤ k) {P4 : ℝ} (hP4 : 0 ≤ P4)
    (hk : 2 * exp 11 * L * P4 ≤ k) (hm : (m : ℝ) ≤ exp L) :
    ((L : ℝ) / k) ^ L * (1 / 2) ^ L * (4 ^ L * (P4 ^ L + (m.choose L : ℝ) * 4 ^ L *
      exp (-((L : ℝ) ^ 4)))) ≤ 2 * exp (-(11 * (L : ℝ))) := by
  have hL0 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hk0 : (0 : ℝ) < k := by have : 0 < k := by omega
                               exact_mod_cast this
  have hLk : (L : ℝ) / k ≤ 1 := (div_le_one hk0).2 (by exact_mod_cast hkL)
  have hLk0 : 0 ≤ (L : ℝ) / k := by positivity
  -- first term
  have t1 : ((L : ℝ) / k) ^ L * (1 / 2) ^ L * (4 ^ L * P4 ^ L) ≤ exp (-(11 * (L : ℝ))) := by
    have e1 : ((L : ℝ) / k) ^ L * (1 / 2) ^ L * (4 ^ L * P4 ^ L) = (2 * L * P4 / k) ^ L := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; field_simp; ring
    rw [e1, show -(11 * (L : ℝ)) = (L : ℕ) * (-11) by ring, exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ L
    rw [div_le_iff₀ hk0, exp_neg]
    have : 2 * L * P4 * exp 11 ≤ k := by linarith
    calc 2 * (L : ℝ) * P4 = 2 * L * P4 * exp 11 * (exp 11)⁻¹ := by
          rw [mul_assoc _ (exp 11), mul_inv_cancel₀ (exp_pos 11).ne', mul_one]
      _ ≤ k * (exp 11)⁻¹ := mul_le_mul_of_nonneg_right this (by positivity)
      _ = (exp 11)⁻¹ * k := mul_comm _ _
  -- second term
  have t2 : ((L : ℝ) / k) ^ L * (1 / 2) ^ L * (4 ^ L * ((m.choose L : ℝ) * 4 ^ L *
      exp (-((L : ℝ) ^ 4)))) ≤ exp (-(11 * (L : ℝ))) := by
    have hch : (m.choose L : ℝ) ≤ exp ((L : ℝ) * L) := by
      have h1 : (m.choose L : ℝ) ≤ (m : ℝ) ^ L := by exact_mod_cast Nat.choose_le_pow m L
      have h2 : (m : ℝ) ^ L ≤ exp L ^ L := pow_le_pow_left₀ (by positivity) hm L
      rw [← exp_nat_mul] at h2
      linarith
    have h8 : (8 : ℝ) ^ L ≤ exp (3 * (L : ℝ)) := by
      rw [show 3 * (L : ℝ) = (L : ℕ) * 3 by ring, exp_nat_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ L
      have := two_le_exp_one
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]; nlinarith
    have e2 : ((L : ℝ) / k) ^ L * (1 / 2) ^ L * (4 ^ L * ((m.choose L : ℝ) * 4 ^ L *
        exp (-((L : ℝ) ^ 4)))) = ((L : ℝ) / k) ^ L * 8 ^ L * (m.choose L : ℝ) *
          exp (-((L : ℝ) ^ 4)) := by
      rw [show (8 : ℝ) ^ L = (1 / 2) ^ L * 4 ^ L * 4 ^ L by
        rw [← mul_pow, ← mul_pow]; norm_num]
      ring
    rw [e2]
    have hpowLk : ((L : ℝ) / k) ^ L ≤ 1 := pow_le_one₀ hLk0 hLk
    calc ((L : ℝ) / k) ^ L * 8 ^ L * (m.choose L : ℝ) * exp (-((L : ℝ) ^ 4))
        ≤ 1 * exp (3 * (L : ℝ)) * exp ((L : ℝ) * L) * exp (-((L : ℝ) ^ 4)) := by
          gcongr
      _ = exp (3 * L + L * L - L ^ 4) := by
          rw [one_mul, ← exp_add, ← exp_add]; ring_nf
      _ ≤ exp (-(11 * (L : ℝ))) := by
          refine exp_le_exp.2 ?_
          nlinarith [sq_nonneg ((L : ℝ) ^ 2 - 16), sq_nonneg ((L : ℝ) - 4)]
  have := add_le_add t1 t2
  calc _ = ((L : ℝ) / k) ^ L * (1 / 2) ^ L * (4 ^ L * P4 ^ L) +
        ((L : ℝ) / k) ^ L * (1 / 2) ^ L * (4 ^ L * ((m.choose L : ℝ) * 4 ^ L *
          exp (-((L : ℝ) ^ 4)))) := by ring
    _ ≤ _ := by linarith

/-- The main boundaries: `e^{-10L} + 2 · 2e^{-11L} ≤ 2 e^{-10L}`. -/
lemma main_arith {L : ℝ} (hL : 2 ≤ L) :
    exp (-(10 * L)) + 2 * (2 * exp (-(11 * L))) ≤ 2 * exp (-(10 * L)) := by
  have h : 4 * exp (-(11 * L)) ≤ exp (-(10 * L)) := by
    refine exp_le_of_log (by norm_num) ?_
    have : log 4 ≤ 2 := by
      rw [show (2 : ℝ) = log (exp 2) from (log_exp 2).symm]
      exact log_le_log (by norm_num) exp_two_ge_four
    linarith
  linarith

/-- The final sum. -/
lemma final_arith {d : ℕ} {L X : ℝ} (hL4 : 4 ≤ L) (hLd : 8 + log (6 * ((d : ℝ) + 2)) ≤ L)
    (hX0 : 0 ≤ X) (hX : X ≤ ((d : ℝ) + 2) * exp (2 * L)) :
    2 * X * exp (-(L ^ 2)) + 4 * exp (-(L ^ 4)) + 4 * exp (-(10 * L)) ≤ exp (-(5 * L)) := by
  have hlog4 : log 4 ≤ 2 := by
    rw [show (2 : ℝ) = log (exp 2) from (log_exp 2).symm]
    exact log_le_log (by norm_num) exp_two_ge_four
  have hlog12 : log 12 ≤ 4 := by
    rw [show (4 : ℝ) = log (exp 4) from (log_exp 4).symm]
    refine log_le_log (by norm_num) ?_
    have := exp_two_ge_four
    rw [show (4 : ℝ) = 2 + 2 by norm_num, exp_add]; nlinarith
  have hd0 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  -- first term
  have a1 : 2 * X * exp (-(L ^ 2)) ≤ exp (-(5 * L)) / 3 := by
    have h1 : 2 * X * exp (-(L ^ 2)) ≤ 2 * ((d : ℝ) + 2) * exp (2 * L - L ^ 2) := by
      rw [sub_eq_add_neg, exp_add]
      have := exp_pos (-(L ^ 2))
      nlinarith
    have h2 : 6 * ((d : ℝ) + 2) * exp (2 * L - L ^ 2) ≤ exp (-(5 * L)) := by
      refine exp_le_of_log (by positivity) ?_
      have hlp : 0 ≤ log (6 * ((d : ℝ) + 2)) := log_nonneg (by linarith)
      have : L ≤ L * (L - 7) := by nlinarith
      nlinarith
    linarith
  have a2 : 4 * exp (-(L ^ 4)) ≤ exp (-(5 * L)) / 3 := by
    have : 12 * exp (-(L ^ 4)) ≤ exp (-(5 * L)) := by
      refine exp_le_of_log (by norm_num) ?_
      nlinarith [sq_nonneg (L ^ 2 - 16), sq_nonneg (L - 4)]
    linarith
  have a3 : 4 * exp (-(10 * L)) ≤ exp (-(5 * L)) / 3 := by
    have : 12 * exp (-(10 * L)) ≤ exp (-(5 * L)) := by
      refine exp_le_of_log (by norm_num) ?_
      linarith
    linarith
  linarith

end CriticalCounting.Walks.Prop31.Scale

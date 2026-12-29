import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Critical hard-core parameters and the angular update

Paper, §2 and Appendix D: "Put `d = Δ − 1 ≥ 2`, `λ = d^d / (d − 1)^(d+1)`. ... the angle
`Y = arsinh √(occupation odds)` satisfies `Y = F(y)`, `F(y) = arsinh(√λ ∏_{i=1}^d sech y_i)`,
where `y_i` is the next angle, zero on failure." and "Write `y∗ = arctanh(1/√d)`".

This file defines

* `CriticalCounting.lamC d` — the critical activity `λ_c(d) = d^d / (d − 1)^(d+1)`;
* `CriticalCounting.angF lam y` — the directed angular update `F(y) = arsinh(√λ ∏ sech y_i)`,
  for an arbitrary number of slots;
* `CriticalCounting.yStar d` — the neutral angle `y∗ = artanh(1/√d)`;

and proves that `y∗` is the fixed point of the critical update (`angF_yStar`), that
`λ_c(d) ≤ 4` for `d ≥ 2`, and that `F` takes values in `[0, arsinh √λ] ⊆ [0, 2)` (the paper's
"Angles lie in `[0, 2]`").
-/

noncomputable section

namespace CriticalCounting

open Real Finset

/-- The critical hard-core activity `λ_c(d) = d^d / (d − 1)^(d+1)` (with `d = Δ − 1`). -/
def lamC (d : ℕ) : ℝ := (d : ℝ) ^ d / ((d : ℝ) - 1) ^ (d + 1)

/-- The directed angular update `F(y) = arsinh(√λ ∏ᵢ sech yᵢ)` on `k` slots
(`sech = 1 / cosh`).  A missing or failed slot is represented by the angle `0`, whose `sech`
is `1`. -/
def angF (lam : ℝ) {k : ℕ} (y : Fin k → ℝ) : ℝ :=
  arsinh (√lam * ∏ i, (cosh (y i))⁻¹)

/-- The neutral angle `y∗ = artanh(1/√d)`, i.e. `tanh² y∗ = 1/d`. -/
def yStar (d : ℕ) : ℝ := artanh (1 / √(d : ℝ))

lemma lamC_pos {d : ℕ} (hd : 2 ≤ d) : 0 < lamC d := by
  have h1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  unfold lamC
  apply div_pos
  · positivity
  · exact pow_pos (by linarith) _

lemma prod_sech_pos {k : ℕ} (y : Fin k → ℝ) : 0 < ∏ i, (cosh (y i))⁻¹ :=
  Finset.prod_pos fun _ _ => inv_pos.mpr (cosh_pos _)

lemma prod_sech_le_one {k : ℕ} (y : Fin k → ℝ) : ∏ i, (cosh (y i))⁻¹ ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (inv_pos.mpr (cosh_pos _)).le)
    (fun _ _ => inv_le_one_of_one_le₀ (one_le_cosh _))

/-- `F` is nonnegative. -/
lemma angF_nonneg (lam : ℝ) {k : ℕ} (y : Fin k → ℝ) : 0 ≤ angF lam y := by
  unfold angF
  rw [arsinh_nonneg_iff]
  exact mul_nonneg (sqrt_nonneg _) (prod_sech_pos y).le

/-- `F ≤ arsinh √λ`. -/
lemma angF_le (lam : ℝ) {k : ℕ} (y : Fin k → ℝ) : angF lam y ≤ arsinh √lam := by
  unfold angF
  apply arsinh_le_arsinh.mpr
  calc √lam * ∏ i, (cosh (y i))⁻¹ ≤ √lam * 1 :=
        mul_le_mul_of_nonneg_left (prod_sech_le_one y) (sqrt_nonneg _)
    _ = √lam := mul_one _

/-- `λ_c(d) ≤ 4` for `d ≥ 2` (equality at `d = 2`). -/
lemma lamC_le_four {d : ℕ} (hd : 2 ≤ d) : lamC d ≤ 4 := by
  -- write d = m + 1 with m ≥ 1: λ = (1 + 1/m)^m (m+1) / m^2 ≤ e (m+1)/m^2 ≤ 4
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  unfold lamC
  push_cast
  rw [show (m : ℝ) + 1 - 1 = m by ring]
  -- (m+1)^(m+1) / m^(m+2) = (1 + 1/m)^m * (m+1) / m^2
  have key : ((m : ℝ) + 1) ^ (m + 1) / (m : ℝ) ^ (m + 1 + 1)
      = (1 + 1 / (m : ℝ)) ^ m * ((m + 1) / m ^ 2) := by
    rw [one_add_div hm0.ne', div_pow]
    field_simp
    ring
  rw [key]
  have he : (1 + 1 / (m : ℝ)) ^ m ≤ exp 1 := by
    calc (1 + 1 / (m : ℝ)) ^ m ≤ (exp (1 / m)) ^ m := by
          apply pow_le_pow_left₀ (by positivity)
          have := add_one_le_exp (1 / (m : ℝ)); linarith
      _ = exp 1 := by rw [← exp_nat_mul]; congr 1; field_simp
  have he3 : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
  have hfrac : ((m : ℝ) + 1) / m ^ 2 ≤ 4 / 3 ∨ m = 1 := by
    rcases eq_or_lt_of_le hm with h | h
    · right; exact_mod_cast h.symm
    · left
      have h2 : (2 : ℝ) ≤ m := by
        have : (1 : ℕ) < m := by exact_mod_cast h
        exact_mod_cast (show 2 ≤ m by omega)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  rcases hfrac with h | h
  · calc (1 + 1 / (m : ℝ)) ^ m * ((m + 1) / m ^ 2) ≤ exp 1 * (4 / 3) := by
          apply mul_le_mul he h (by positivity) (exp_pos 1).le
      _ ≤ 3 * (4 / 3) := by nlinarith
      _ = 4 := by norm_num
  · subst h; norm_num

lemma sqrt_lamC_le_two {d : ℕ} (hd : 2 ≤ d) : √(lamC d) ≤ 2 := by
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  exact sqrt_le_sqrt (lamC_le_four hd)

lemma arsinh_lt_self {x : ℝ} (hx : 0 < x) : arsinh x < x := by
  have : sinh (arsinh x) = x := sinh_arsinh x
  have h0 : 0 < arsinh x := arsinh_pos_iff.mpr hx
  have := self_lt_sinh_iff.mpr h0
  linarith [sinh_arsinh x]

/-- Angles of the critical update lie in `[0, 2)` (paper: "Angles lie in `[0, 2]`"). -/
lemma angF_mem_Ico {d k : ℕ} (hd : 2 ≤ d) (y : Fin k → ℝ) :
    0 ≤ angF (lamC d) y ∧ angF (lamC d) y < 2 := by
  refine ⟨angF_nonneg _ y, ?_⟩
  have h1 := angF_le (lamC d) y
  have hpos : 0 < √(lamC d) := sqrt_pos.mpr (lamC_pos hd)
  have h2 := arsinh_lt_self hpos
  linarith [sqrt_lamC_le_two hd]

/-- `tanh y∗ = 1/√d`. -/
lemma tanh_yStar {d : ℕ} (hd : 2 ≤ d) : tanh (yStar d) = 1 / √(d : ℝ) := by
  have h1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hs : 1 < √(d : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt (by norm_num) h1
  unfold yStar
  apply tanh_artanh
  constructor
  · have : 0 < 1 / √(d : ℝ) := by positivity
    linarith
  · rw [div_lt_one (by linarith)]; exact hs

/-- `cosh² y∗ = d/(d−1)`. -/
lemma cosh_sq_yStar {d : ℕ} (hd : 2 ≤ d) : cosh (yStar d) ^ 2 = d / ((d : ℝ) - 1) := by
  have h1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have ht := tanh_yStar hd
  have hc := cosh_pos (yStar d)
  -- tanh² = 1 - 1/cosh²
  have hth : tanh (yStar d) ^ 2 = 1 - 1 / cosh (yStar d) ^ 2 := by
    rw [tanh_eq_sinh_div_cosh, div_pow, sinh_sq]; field_simp
  rw [ht, div_pow, sq_sqrt (by linarith), one_pow] at hth
  have : 1 / cosh (yStar d) ^ 2 = ((d : ℝ) - 1) / d := by
    field_simp at hth ⊢; linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  have hc2 : 0 < cosh (yStar d) ^ 2 := by positivity
  field_simp at this ⊢
  nlinarith

/-- `sinh² y∗ = 1/(d−1)`. -/
lemma sinh_sq_yStar {d : ℕ} (hd : 2 ≤ d) : sinh (yStar d) ^ 2 = 1 / ((d : ℝ) - 1) := by
  have h1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hne : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  rw [sinh_sq, cosh_sq_yStar hd]
  field_simp
  ring

lemma yStar_pos {d : ℕ} (hd : 2 ≤ d) : 0 < yStar d := by
  have h1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hs : 1 < √(d : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt (by norm_num) h1
  unfold yStar
  apply artanh_pos
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]; exact hs

/-- **The neutral angle is the fixed point of the critical update**:
`F(y∗, …, y∗) = y∗` at `λ = λ_c(d)` with `d` slots. -/
theorem angF_yStar {d : ℕ} (hd : 2 ≤ d) :
    angF (lamC d) (fun _ : Fin d => yStar d) = yStar d := by
  have h1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  unfold angF
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- show √λ · (sech y∗)^d = sinh y∗, both positive, by comparing squares
  have hsinh : 0 < sinh (yStar d) := sinh_pos_iff.mpr (yStar_pos hd)
  have hlhs : 0 ≤ √(lamC d) * (cosh (yStar d))⁻¹ ^ d := by positivity
  suffices h : √(lamC d) * (cosh (yStar d))⁻¹ ^ d = sinh (yStar d) by
    rw [h, arsinh_sinh]
  apply (sq_eq_sq₀ hlhs hsinh.le).mp
  rw [mul_pow, sq_sqrt (lamC_pos hd).le, sinh_sq_yStar hd, ← pow_mul, inv_pow,
    show d * 2 = 2 * d by ring, pow_mul, cosh_sq_yStar hd]
  have hne : (d : ℝ) - 1 ≠ 0 := ne_of_gt hd1
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  unfold lamC
  rw [div_pow]
  field_simp
  ring

end CriticalCounting

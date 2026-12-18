import CriticalCounting.Walks.HardCore.Prop31
import CriticalCounting.Walks.HardCore.Check
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.RCLike.Basic

/-!
# Walks/HardCore/CompleteTrue: the true Horner intermediates of §3.3

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3,
paragraph "Why a small trial succeeds" (`paper/critical-counting-walks.tex`):

> For the true angles set `b_i = b₀ ∏_{j ≤ i} C(y_j)^{-1}` and evaluate the intermediate `u`
> backwards to `j = 1` by Horner's rule with `x = (y, F(y))`. All residuals vanish except the last
> row at `j = 0`, which is `O_Δ(τ)`. These intermediate values are uniformly bounded analytic
> functions of `y` on a fixed neighborhood of the true box. Indeed `C ≥ 1` on the real line and
> the derivatives are uniformly bounded near the box by the exponential series. The same series
> bounds the intermediate values since `j!/(j+k)! ≤ 1/k!`.

This file treats the real side: the Horner values, the residual identities and the pointwise
bounds.  The complex side (analyticity on a fixed neighbourhood) is `CompleteAnalytic.lean`.

## Formalization

* `hornerU J x z top j = ∑_{k < J−j} x^k j!/(j+k)! z_{j+k} + x^{J−j} j!/J! top` (any field of
  characteristic zero): the closed form of the backward recursion `u_J = top`,
  `u_j = x/(j+1) u_{j+1} + z_j` (`hornerU_self`, `hornerU_step`).
* `norm_hornerU_le` (**"`j!/(j+k)! ≤ 1/k!`"**): over `ℝ` or `ℂ`, `‖u_j‖ ≤ Z e^{‖x‖}` when all
  `‖z_k‖, ‖top‖ ≤ Z` — uniformly in `J`.
* `bT b₀ y k = b₀ ∏_{j < k} sech y_j`, `xT y = (y, F(y))`, `zT`, `topT`, and the true intermediate
  `uT m b₀ y i j` (`= bT i` at `j = 0`, the Horner value with `J = 2m + 1` otherwise).
* `rowRes_uT_succ`: every true residual with `1 ≤ j < J` vanishes;
  `rowRes_uT_zero_lt`, `rowRes_uT_zero_last`: the residuals at `j = 0` are
  `b_i − C(y_i) b_{i+1}` (rows `i < d`) and `b_d − S(F(y))` (last row).
* `abs_rowRes_uT_le`: on the box, under `OrderOK m τ` and `b₀ ∈ [√λ − τ, √λ]`, **every** true
  residual has modulus `≤ 16 τ`.
* `abs_uT_le`: on the box `|u_{i,j}(y)| ≤ 2e²` for `j ≤ J` (uniformly in `m`).

## Deviation from the paper

* The paper takes `b_i = b₀ ∏_{j ≤ i} C(y_j)^{-1}`, making the residuals of the rows `i ≤ d` at
  `j = 0` vanish exactly.  We take `b_i = b₀ ∏_{j ≤ i} sech y_j` instead (paper indexing), which
  is independent of the truncation order `m`; those residuals become
  `b_{i−1} C(y_i) (C(y_i)^{-1} − sech y_i) = O(τ)` (`≤ 16 τ`), and the last-row residual becomes
  `(b₀ − √λ)∏ sech y_j + sinh F − S(F) = O(τ)`.  Only `O(τ)` residuals are needed downstream,
  exactly as for the paper's last row.  The analyticity of `sech` near the real box is then the
  only input about `C` on the complex side (no `m`-uniform lower bound for `|C|` is needed).
* Rows are zero-based as in `Rows.lean`: row `i` is the paper's row `i + 1`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting
open scoped Nat

/-! ### The Horner recursion in closed form -/

section Horner

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- The Horner value `u_j` for `u_J = top`, `u_j = x/(j+1) u_{j+1} + z_j`, in closed form. -/
def hornerU (J : ℕ) (x : 𝕜) (z : ℕ → 𝕜) (top : 𝕜) (j : ℕ) : 𝕜 :=
  ∑ k ∈ range (J - j), x ^ k * ((j ! : 𝕜) / ((j + k)! : 𝕜)) * z (j + k)
    + x ^ (J - j) * ((j ! : 𝕜) / (J ! : 𝕜)) * top

lemma hornerU_self (J : ℕ) (x : 𝕜) (z : ℕ → 𝕜) (top : 𝕜) : hornerU J x z top J = top := by
  have : (J ! : 𝕜) ≠ 0 := by exact_mod_cast (Nat.factorial_pos J).ne'
  simp [hornerU, this]

/-- The backward recursion `u_j = x/(j+1) u_{j+1} + z_j` for `j < J`. -/
lemma hornerU_step {J j : ℕ} (hj : j < J) (x : 𝕜) (z : ℕ → 𝕜) (top : 𝕜) :
    hornerU J x z top j = x / ((j : 𝕜) + 1) * hornerU J x z top (j + 1) + z j := by
  obtain ⟨n, rfl⟩ : ∃ n, J = j + 1 + n := ⟨J - (j + 1), by omega⟩
  have e1 : j + 1 + n - j = n + 1 := by omega
  have e2 : j + 1 + n - (j + 1) = n := by omega
  unfold hornerU
  rw [e1, e2, sum_range_succ']
  have hj1 : ((j : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hfj : ((j + 1)! : 𝕜) = ((j : 𝕜) + 1) * (j ! : 𝕜) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [mul_add, mul_sum]
  have hterm : ∀ k ∈ range n, x ^ (k + 1) * ((j ! : 𝕜) / ((j + (k + 1))! : 𝕜)) * z (j + (k + 1))
      = x / ((j : 𝕜) + 1) * (x ^ k * (((j + 1)! : 𝕜) / ((j + 1 + k)! : 𝕜)) * z (j + 1 + k)) := by
    intro k _
    rw [show j + (k + 1) = j + 1 + k by ring, hfj]
    field_simp
    ring
  rw [sum_congr rfl hterm]
  have hlast : x ^ (n + 1) * ((j ! : 𝕜) / ((j + 1 + n)! : 𝕜)) * top
      = x / ((j : 𝕜) + 1) * (x ^ n * (((j + 1)! : 𝕜) / ((j + 1 + n)! : 𝕜)) * top) := by
    rw [hfj]
    field_simp
    ring
  rw [hlast]
  simp only [pow_zero, add_zero, one_mul]
  have : (j ! : 𝕜) / (j ! : 𝕜) = 1 := div_self (by exact_mod_cast (Nat.factorial_pos j).ne')
  rw [this, one_mul]
  ring

/-- The Horner value at `0`: `∑_{k<J} x^k/k! z_k + x^J/J! top`. -/
lemma hornerU_zero (J : ℕ) (x : 𝕜) (z : ℕ → 𝕜) (top : 𝕜) :
    hornerU J x z top 0 = ∑ k ∈ range J, x ^ k / (k ! : 𝕜) * z k + x ^ J / (J ! : 𝕜) * top := by
  unfold hornerU
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, Nat.sub_zero]
  congr 1
  · exact sum_congr rfl fun k _ => by ring
  · ring

end Horner

section HornerNorm

variable {𝕜 : Type*} [RCLike 𝕜]

lemma factorial_ratio_le (j k : ℕ) : (j ! : ℝ) / ((j + k)! : ℝ) ≤ 1 / (k ! : ℝ) := by
  have h := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j k)
  have h' : (j ! : ℝ) * (k ! : ℝ) ≤ ((j + k)! : ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **Uniform bound on the Horner values** (`j!/(j+k)! ≤ 1/k!`): if `‖z_k‖ ≤ Z` and `‖top‖ ≤ Z`
then `‖u_j‖ ≤ Z e^{‖x‖}` for every `j ≤ J`, uniformly in `J`. -/
theorem norm_hornerU_le (J : ℕ) (x : 𝕜) (z : ℕ → 𝕜) (top : 𝕜) {Z : ℝ}
    (hz : ∀ k, ‖z k‖ ≤ Z) (htop : ‖top‖ ≤ Z) {j : ℕ} (hj : j ≤ J) :
    ‖hornerU J x z top j‖ ≤ Z * exp ‖x‖ := by
  have hZ : 0 ≤ Z := (norm_nonneg _).trans htop
  have hx := norm_nonneg x
  have hfac : ∀ a b : ℕ, ‖((a ! : 𝕜) / (b ! : 𝕜))‖ = (a ! : ℝ) / (b ! : ℝ) := by
    intro a b
    rw [norm_div, RCLike.norm_natCast, RCLike.norm_natCast]
  unfold hornerU
  calc ‖∑ k ∈ range (J - j), x ^ k * ((j ! : 𝕜) / ((j + k)! : 𝕜)) * z (j + k)
        + x ^ (J - j) * ((j ! : 𝕜) / (J ! : 𝕜)) * top‖
      ≤ ∑ k ∈ range (J - j), ‖x‖ ^ k / (k ! : ℝ) * Z + ‖x‖ ^ (J - j) / ((J - j)! : ℝ) * Z := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
          (sum_le_sum fun k _ => ?_)) ?_)
        · rw [norm_mul, norm_mul, norm_pow, hfac]
          have h1 := factorial_ratio_le j k
          calc ‖x‖ ^ k * ((j ! : ℝ) / ((j + k)! : ℝ)) * ‖z (j + k)‖
              ≤ ‖x‖ ^ k * (1 / (k ! : ℝ)) * Z := by gcongr; exact hz _
            _ = ‖x‖ ^ k / (k ! : ℝ) * Z := by ring
        · rw [norm_mul, norm_mul, norm_pow, hfac]
          have h1 := factorial_ratio_le j (J - j)
          rw [show j + (J - j) = J by omega] at h1
          calc ‖x‖ ^ (J - j) * ((j ! : ℝ) / (J ! : ℝ)) * ‖top‖
              ≤ ‖x‖ ^ (J - j) * (1 / ((J - j)! : ℝ)) * Z := by gcongr
            _ = ‖x‖ ^ (J - j) / ((J - j)! : ℝ) * Z := by ring
    _ = Z * (∑ k ∈ range (J - j + 1), ‖x‖ ^ k / (k ! : ℝ)) := by
        rw [sum_range_succ, mul_add, mul_sum]
        congr 1
        · exact sum_congr rfl fun k _ => by ring
        · ring
    _ ≤ Z * exp ‖x‖ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx _) hZ

end HornerNorm

/-! ### The true intermediates -/

section TrueInt

variable {d : ℕ}

/-- `b_k(y) = b₀ ∏_{j < k} sech y_j` (zero-based: `b_0 = b₀`). -/
def bT (b₀ : ℝ) (y : Fin d → ℝ) (k : ℕ) : ℝ :=
  b₀ * ∏ j : Fin d, if (j : ℕ) < k then (cosh (y j))⁻¹ else 1

/-- `x = (y, F(y))` (zero-based rows; the last entry is `F(y)`). -/
def xT (y : Fin d → ℝ) (i : Fin (d + 1)) : ℝ :=
  if h : (i : ℕ) < d then y ⟨i, h⟩ else angF (lamC d) y

/-- The inhomogeneous terms of row `i`: `b_{i+1} 1_{k even}` (rows `i < d`), `1_{k odd}` (last). -/
def zT (b₀ : ℝ) (y : Fin d → ℝ) (i : Fin (d + 1)) (k : ℕ) : ℝ :=
  if (i : ℕ) < d then (if Even k then bT b₀ y ((i : ℕ) + 1) else 0) else (if Even k then 0 else 1)

/-- The top value `u_{i,J} = 1_{i = last}`. -/
def topT (i : Fin (d + 1)) : ℝ := if i = Fin.last d then 1 else 0

/-- The true intermediate `u_{i,j}(y)`: `b_i` at `j = 0`, the Horner value (`J = 2m+1`) otherwise. -/
def uT (m : ℕ) (b₀ : ℝ) (y : Fin d → ℝ) (i : Fin (d + 1)) (j : ℕ) : ℝ :=
  if j = 0 then bT b₀ y i else hornerU (2 * m + 1) (xT y i) (zT b₀ y i) (topT i) j

lemma bT_zero (b₀ : ℝ) (y : Fin d → ℝ) : bT b₀ y 0 = b₀ := by simp [bT]

lemma bT_succ (b₀ : ℝ) (y : Fin d → ℝ) {k : ℕ} (hk : k < d) :
    bT b₀ y (k + 1) = bT b₀ y k * (cosh (y ⟨k, hk⟩))⁻¹ := by
  unfold bT
  have e : ∀ j : Fin d, (if (j : ℕ) < k + 1 then (cosh (y j))⁻¹ else 1)
      = (if (j : ℕ) < k then (cosh (y j))⁻¹ else 1)
        * (if j = ⟨k, hk⟩ then (cosh (y j))⁻¹ else 1) := by
    intro j
    by_cases h1 : (j : ℕ) < k
    · have : j ≠ ⟨k, hk⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      simp [h1, this, show (j : ℕ) < k + 1 by omega]
    · by_cases h2 : (j : ℕ) = k
      · have : j = ⟨k, hk⟩ := Fin.ext h2
        simp [this]
      · have : j ≠ ⟨k, hk⟩ := fun h => h2 (by rw [h])
        simp [h1, this, show ¬ (j : ℕ) < k + 1 by omega]
  simp_rw [e, prod_mul_distrib, prod_ite_eq' univ (⟨k, hk⟩ : Fin d), if_pos (mem_univ _)]
  ring

lemma bT_last (b₀ : ℝ) (y : Fin d → ℝ) : bT b₀ y d = b₀ * ∏ j, (cosh (y j))⁻¹ := by
  unfold bT
  congr 1
  exact prod_congr rfl fun j _ => by simp [j.isLt]

lemma bT_nonneg {b₀ : ℝ} (hb : 0 ≤ b₀) (y : Fin d → ℝ) (k : ℕ) : 0 ≤ bT b₀ y k := by
  unfold bT
  refine mul_nonneg hb (prod_nonneg fun j _ => ?_)
  split_ifs
  · exact (inv_pos.mpr (cosh_pos _)).le
  · exact zero_le_one

lemma bT_le {b₀ : ℝ} (hb : 0 ≤ b₀) (y : Fin d → ℝ) (k : ℕ) : bT b₀ y k ≤ b₀ := by
  unfold bT
  have : ∏ j : Fin d, (if (j : ℕ) < k then (cosh (y j))⁻¹ else 1) ≤ 1 := by
    refine prod_le_one (fun j _ => ?_) (fun j _ => ?_)
    · split_ifs
      · exact (inv_pos.mpr (cosh_pos _)).le
      · exact zero_le_one
    · split_ifs
      · exact inv_le_one_of_one_le₀ (one_le_cosh _)
      · exact le_rfl
  nlinarith

lemma uT_zero (m : ℕ) (b₀ : ℝ) (y : Fin d → ℝ) (i : Fin (d + 1)) :
    uT m b₀ y i 0 = bT b₀ y i := by simp [uT]

lemma uT_top (m : ℕ) (b₀ : ℝ) (y : Fin d → ℝ) (i : Fin (d + 1)) :
    uT m b₀ y i (2 * m + 1) = topT i := by
  simp [uT, hornerU_self]

/-- The true residual with `1 ≤ j < J` vanishes. -/
lemma rowRes_uT_succ (m : ℕ) (b₀ : ℝ) (y : Fin d → ℝ) (i : Fin (d + 1)) {j : ℕ} (hj0 : j ≠ 0)
    (hj : j < 2 * m + 1) :
    rowRes d (xT y) (uT m b₀ y) (bT b₀ y) i j = 0 := by
  unfold rowRes
  rw [show uT m b₀ y i j = hornerU (2 * m + 1) (xT y i) (zT b₀ y i) (topT i) j by
      simp [uT, hj0],
    show uT m b₀ y i (j + 1) = hornerU (2 * m + 1) (xT y i) (zT b₀ y i) (topT i) (j + 1) by
      simp [uT], hornerU_step hj]
  simp only [zT]
  ring

/-- The true residual at `j = 0`: `b_i` minus the Horner value at `0`. -/
lemma rowRes_uT_zero (m : ℕ) (b₀ : ℝ) (y : Fin d → ℝ) (i : Fin (d + 1)) :
    rowRes d (xT y) (uT m b₀ y) (bT b₀ y) i 0
      = bT b₀ y i - hornerU (2 * m + 1) (xT y i) (zT b₀ y i) (topT i) 0 := by
  unfold rowRes
  rw [hornerU_step (show 0 < 2 * m + 1 by omega)]
  simp only [uT, if_true, one_ne_zero, if_false, Nat.cast_zero, zero_add, div_one, zT]
  ring

lemma hornerU_zero_lt (m : ℕ) (b₀ : ℝ) (y : Fin d → ℝ) (i : Fin (d + 1)) (hi : (i : ℕ) < d) :
    hornerU (2 * m + 1) (xT y i) (zT b₀ y i) (topT i) 0
      = bT b₀ y ((i : ℕ) + 1) * Cpoly m (y ⟨i, hi⟩) := by
  have htop : topT i = 0 := by
    unfold topT; rw [if_neg]; intro h; rw [h] at hi; simp at hi
  rw [hornerU_zero, htop, mul_zero, add_zero, ← Check.sum_even m (y ⟨i, hi⟩), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [xT, zT, hi, dif_pos, if_true]
  split_ifs <;> ring

lemma hornerU_zero_last (m : ℕ) (b₀ : ℝ) (y : Fin d → ℝ) :
    hornerU (2 * m + 1) (xT y (Fin.last d)) (zT b₀ y (Fin.last d)) (topT (Fin.last d)) 0
      = Spoly m (angF (lamC d) y) := by
  rw [hornerU_zero, ← Check.sum_odd m (angF (lamC d) y)]
  simp only [xT, zT, topT, Fin.val_last, lt_irrefl, dif_neg, if_false, if_true, not_false_eq_true,
    mul_one]

/-! ### Bounds on the box -/

lemma abs_le_two_of_mem_realBox (hd : 2 ≤ d) {y : Fin d → ℝ} (hy : y ∈ realBox d) (j : Fin d) :
    |y j| ≤ 2 := by
  rw [abs_of_nonneg (hy j).1]; exact (hy j).2.trans (A0_lt_two hd).le

lemma abs_xT_le (hd : 2 ≤ d) {y : Fin d → ℝ} (hy : y ∈ realBox d) (i : Fin (d + 1)) :
    |xT y i| ≤ 2 := by
  unfold xT
  split_ifs with h
  · exact abs_le_two_of_mem_realBox hd hy _
  · have := angF_mem_Ico hd y
    rw [abs_of_nonneg this.1]; exact this.2.le

/-- On the box, `|u_{i,j}(y)| ≤ 2 e²` for `j ≤ J`. -/
theorem abs_uT_le (hd : 2 ≤ d) {b₀ : ℝ} (hb0 : 0 ≤ b₀) (hb2 : b₀ ≤ 2) {y : Fin d → ℝ}
    (hy : y ∈ realBox d) (m : ℕ) (i : Fin (d + 1)) {j : ℕ} (hj : j ≤ 2 * m + 1) :
    |uT m b₀ y i j| ≤ 2 * exp 2 := by
  have he : (1 : ℝ) ≤ exp 2 := one_le_exp (by norm_num)
  unfold uT
  split_ifs
  · rw [abs_of_nonneg (bT_nonneg hb0 y _)]
    nlinarith [bT_le hb0 y (i : ℕ)]
  · have hz : ∀ k, ‖zT b₀ y i k‖ ≤ 2 := by
      intro k
      rw [Real.norm_eq_abs]
      unfold zT
      split_ifs <;> simp [abs_of_nonneg (bT_nonneg hb0 y _), (bT_le hb0 y _).trans hb2]
    have htop : ‖topT i‖ ≤ 2 := by
      rw [Real.norm_eq_abs]; unfold topT; split_ifs <;> norm_num
    have h := norm_hornerU_le (2 * m + 1) (xT y i) (zT b₀ y i) (topT i) hz htop hj
    rw [Real.norm_eq_abs] at h
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    gcongr
    exact abs_xT_le hd hy i

/-- **All true residuals are `O(τ)`** on the box: `|E_{i,j}(true)| ≤ 16 τ` for `j < J`. -/
theorem abs_rowRes_uT_le (hd : 2 ≤ d) {m : ℕ} {τ : ℝ} (hm : OrderOK m τ) {b₀ : ℝ} (hb0 : 0 ≤ b₀)
    (hb1 : b₀ ≤ √(lamC d)) (hb2 : √(lamC d) - b₀ ≤ τ) {y : Fin d → ℝ} (hy : y ∈ realBox d)
    (i : Fin (d + 1)) {j : ℕ} (hj : j < 2 * m + 1) :
    |rowRes d (xT y) (uT m b₀ y) (bT b₀ y) i j| ≤ 16 * τ := by
  have hτ := hm.tau_pos
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [rowRes_uT_zero]
    by_cases hi : (i : ℕ) < d
    · rw [hornerU_zero_lt m b₀ y i hi, bT_succ b₀ y hi]
      set yi := y ⟨i, hi⟩
      have hC := one_le_Cpoly m yi
      have hC8 : Cpoly m yi ≤ 8 := by
        refine (Cpoly_le_cosh m yi).trans ((cosh_le_cosh.mpr ?_).trans Check.cosh_two_lt_eight.le)
        rw [abs_two]; exact abs_le_two_of_mem_realBox hd hy _
      have hsech := abs_inv_Cpoly_sub_sech_le hm yi
      have hb := bT_nonneg hb0 y (i : ℕ)
      have hb' : bT b₀ y (i : ℕ) ≤ 2 := (bT_le hb0 y _).trans (hb1.trans (sqrt_lamC_le_two hd))
      have e : bT b₀ y (i : ℕ) - bT b₀ y (i : ℕ) * (cosh yi)⁻¹ * Cpoly m yi
          = bT b₀ y (i : ℕ) * Cpoly m yi * ((Cpoly m yi)⁻¹ - (cosh yi)⁻¹) := by
        field_simp
      rw [e, abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg (by linarith : (0:ℝ) ≤ Cpoly m yi)]
      calc bT b₀ y (i : ℕ) * Cpoly m yi * |(Cpoly m yi)⁻¹ - (cosh yi)⁻¹|
          ≤ 2 * 8 * τ := by gcongr
        _ = 16 * τ := by ring
    · have hil : i = Fin.last d := Fin.ext (by have := i.isLt; simp; omega)
      subst hil
      rw [hornerU_zero_last, show ((Fin.last d : Fin (d + 1)) : ℕ) = d from rfl, bT_last]
      have hF := angF_mem_Ico hd y
      have hS := abs_Spoly_sub_sinh_le hm (x := angF (lamC d) y)
        (by rw [abs_of_nonneg hF.1]; exact hF.2.le)
      have hsinh : sinh (angF (lamC d) y) = √(lamC d) * ∏ j, (cosh (y j))⁻¹ := by
        unfold angF; rw [sinh_arsinh]
      have hp0 := (prod_sech_pos y).le
      have hp1 := prod_sech_le_one y
      have h1 : |b₀ * ∏ j, (cosh (y j))⁻¹ - sinh (angF (lamC d) y)| ≤ τ := by
        rw [hsinh, ← sub_mul, abs_mul, abs_of_nonneg hp0, abs_sub_comm,
          abs_of_nonneg (by linarith)]
        nlinarith
      calc |b₀ * ∏ j, (cosh (y j))⁻¹ - Spoly m (angF (lamC d) y)|
          ≤ |b₀ * ∏ j, (cosh (y j))⁻¹ - sinh (angF (lamC d) y)|
            + |sinh (angF (lamC d) y) - Spoly m (angF (lamC d) y)| := abs_sub_le _ _ _
        _ ≤ τ + τ := add_le_add h1 (by rw [abs_sub_comm]; exact hS)
        _ ≤ 16 * τ := by linarith
  · rw [rowRes_uT_succ m b₀ y i hj0.ne' hj, abs_zero]; positivity

end TrueInt

end CriticalCounting.Walks.HardCore

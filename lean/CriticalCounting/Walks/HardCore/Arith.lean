import CriticalCounting.Walks.HardCore.CheckPoly
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Walks/HardCore/Arith: exact rational building blocks of §3.3 "Arithmetic"

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.2–§3.3:

> **The checks.** Choose a dyadic `b₀ ∈ [0, √λ]` within `τ` of `√λ`. ...
>
> **Arithmetic.** All sizes and reciprocal tolerances through this trial are bounded by
> `exp(poly_Δ(1 + log((n+2)/ε)))`. All calculations can use rationals. To evaluate `F(q)` within
> `τ`, construct `C, S, b₀` at tolerance `τ/(8Δ)`, using a dyadic lower approximation for the
> square root. Solve `S(u) = b₀ ∏_i C(q_i)^{-1}` on `[0,2]` by bisection to within `τ/2`. Since
> `S' ≥ 1`, the polynomial errors contribute at most `(2d+2)τ/(8Δ)`. For the top ratio
> approximate each `sech` by `1/C` within `θ/(16Δ)` before squaring and round the ratio within
> `θ/2`, since `λ ≤ 4`. Rounding each response anew bounds its bit length.

This file holds the computable (`ℚ`, no `Real`, no choice in data) building blocks and their
real-valued correctness theorems; `ArithEval.lean` assembles `evalFQ` (the evaluation of `F`)
and `topRatioQ` (the top ratio).

## Definitions (all computable)

* `gridExp tol = clog₂ ⌈1/tol⌉₊` — the least `e` with `2^e ≥ ⌈1/tol⌉`, so `2^{-e} ≤ tol`
  (`inv_two_pow_gridExp_le`), `2^e ≤ 2⌈1/tol⌉₊ + 1` (`two_pow_gridExp_le`) and
  `e ≤ size ⌈1/tol⌉₊` (`gridExp_le_size`).  This is the Python reference's `grid`.
* `roundDown x δ = ⌊x 2^e⌋ / 2^e` (`e = gridExp δ`): dyadic rounding, `x − δ < · ≤ x`.
* `lowerSqrt x tol = isqrt(⌊x 4^e⌋₊) / 2^e`: dyadic, `0 ≤ · ≤ √x`, `√x − · ≤ tol`.
* `CpolyQ m x`, `SpolyQ m x`: the two truncated series evaluated exactly in `ℚ`;
  `CpolyQ_cast`, `SpolyQ_cast`: the casts are `Cpoly m x`, `Spoly m x`.
* `truncOrder tol = 4 + 2 gridExp tol`: a closed-form series order with
  `OrderOK (truncOrder tol) tol` (`orderOK_truncOrder`), at most `4 + 2 size ⌈1/tol⌉₊`
  (`truncOrder_le_size`); for `0 < tol ≤ 2`, `2^{truncOrder tol} ≤ 64/tol²`
  (`two_pow_truncOrder_le`), i.e. `truncOrder tol ≤ 2 log₂(1/tol) + 6` (`truncOrder_le_logb`).
* `leastOrder tol`: **the paper's order**, the least `m ≥ 4` with `4(2/3)^m ≤ tol`, found by a
  linear search over `[4, truncOrder tol]` (at most `2 gridExp tol + 1` tests, `orderSearch`).
  `leastOrder_isLeast : IsLeast {m | OrderOK m tol} (leastOrder tol)`, `orderOK_leastOrder`,
  `leastOrder_le_truncOrder`, and below it the condition fails
  (`lt_four_mul_pow_pred_leastOrder` : `4 < leastOrder tol → tol < 4(2/3)^{leastOrder tol − 1}`,
  i.e. `leastOrder tol < log_{3/2}(4/tol) + 1`).
* `lamQ d = d^d/(d−1)^{d+1}` with `lamQ_cast : (lamQ d : ℝ) = lamC d`.
* `clampQ lo hi x = max lo (min hi x)`: projection onto `[lo, hi]`, nonexpansive towards any
  target in `[lo, hi]` (`abs_clampQ_sub_le`).
* `bisect P n lo hi`: `n` halving steps of a bisection on `ℕ`, with `bisect_spec`.

## Deviations

* **Series order.** The paper takes the *least* `m ≥ 4` with `4(2/3)^m ≤ τ`; that is
  `leastOrder τ` here (`leastOrder_isLeast`).  The evaluation routines of `ArithEval.lean`
  (`fOrder`, `topOrder`) instead use the closed form `truncOrder = 4 + 2 clog₂⌈1/τ⌉₊`, which
  satisfies the same condition (`orderOK_truncOrder`) and is at most `2 log₂(1/τ) + 6` for
  `τ ≤ 2` (`truncOrder_le_logb`), against `≈ 1.71 log₂(1/τ) + 4.4` for the least order.  Only
  `OrderOK` is used by the correctness proofs, so either order may be used.  The *check order*
  `m` of (3.8)–(3.9), with `J = 2m + 1` in the acceptance test (3.11), is not chosen in this
  file: `Check.lean` and the acceptance lemmas take any `m` with `OrderOK m τ`; the paper's
  choice is `m = leastOrder τ`, and `truncOrder τ` gives a slightly larger `J`.
* Python's `lower_sqrt` floors `B² x` with the integer square root, exactly as here.
* **Bit lengths.** `CpolyQ`, `SpolyQ` are exact rational power sums (not Horner form) at
  rational points of arbitrary size.  Only the outputs' sizes and the iteration counts are
  bounded here (`roundDown_eq`, `two_pow_gridExp_le`, `gridExp_le_size`, `truncOrder_le_size`,
  `two_pow_truncOrder_le`, `leastOrder_le_truncOrder`, and `fIndex_lt` in `ArithEval.lean`); no
  bound on the bit length of intermediate values is proved (left to the cost lane).
-/

open Finset Real
open scoped Nat

namespace CriticalCounting.Walks.HardCore.Arith

open CriticalCounting

/-! ### The dyadic grid -/

/-- `gridExp tol = clog₂ ⌈1/tol⌉₊`: the least `e` with `2^e ≥ ⌈1/tol⌉₊`. -/
def gridExp (tol : ℚ) : ℕ := Nat.clog 2 ⌈tol⁻¹⌉₊

lemma inv_le_two_pow_gridExp (tol : ℚ) : tol⁻¹ ≤ (2 : ℚ) ^ gridExp tol := by
  have h1 : tol⁻¹ ≤ (⌈tol⁻¹⌉₊ : ℚ) := Nat.le_ceil _
  have h2 : ⌈tol⁻¹⌉₊ ≤ 2 ^ gridExp tol := Nat.le_pow_clog (by norm_num) _
  have h2' : (⌈tol⁻¹⌉₊ : ℚ) ≤ ((2 ^ gridExp tol : ℕ) : ℚ) := by exact_mod_cast h2
  push_cast at h2'
  linarith

/-- `2^{-gridExp tol} ≤ tol` for `tol > 0`. -/
lemma inv_two_pow_gridExp_le {tol : ℚ} (h : 0 < tol) : ((2 : ℚ) ^ gridExp tol)⁻¹ ≤ tol := by
  rw [inv_le_comm₀ (by positivity) h]
  exact inv_le_two_pow_gridExp tol

lemma inv_two_pow_gridExp_le_real {tol : ℚ} (h : 0 < tol) :
    ((2 : ℝ) ^ gridExp tol)⁻¹ ≤ (tol : ℝ) := by
  have h' := inv_two_pow_gridExp_le h
  have : ((((2 : ℚ) ^ gridExp tol)⁻¹ : ℚ) : ℝ) ≤ (tol : ℝ) := Rat.cast_le.mpr h'
  push_cast at this
  exact this

/-- The grid is not too fine: `2^{gridExp tol} ≤ 2⌈1/tol⌉₊ + 1` (for the cost analysis). -/
lemma two_pow_gridExp_le (tol : ℚ) : 2 ^ gridExp tol ≤ 2 * ⌈tol⁻¹⌉₊ + 1 := by
  unfold gridExp
  set x := ⌈tol⁻¹⌉₊
  rcases Nat.lt_or_ge 1 x with hx | hx
  · have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hx
    rw [Nat.pred_eq_sub_one] at h
    have hp : 1 ≤ Nat.clog 2 x := Nat.clog_pos (by norm_num) hx
    have e : 2 ^ Nat.clog 2 x = 2 ^ (Nat.clog 2 x - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    omega
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with h | h <;> rw [h] <;> simp

/-- `gridExp tol ≤ size ⌈1/tol⌉₊` (the bit length of `⌈1/tol⌉`). -/
lemma gridExp_le_size (tol : ℚ) : gridExp tol ≤ Nat.size ⌈tol⁻¹⌉₊ :=
  Nat.clog_le_of_le_pow (Nat.lt_size_self _).le

/-! ### Dyadic rounding -/

/-- Round `x` down to the dyadic grid of mesh `2^{-gridExp δ} ≤ δ`. -/
def roundDown (x δ : ℚ) : ℚ := (⌊x * 2 ^ gridExp δ⌋ : ℚ) / 2 ^ gridExp δ

lemma roundDown_le (x δ : ℚ) : roundDown x δ ≤ x := by
  unfold roundDown
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

lemma sub_lt_roundDown {x δ : ℚ} (hδ : 0 < δ) : x - δ < roundDown x δ := by
  unfold roundDown
  have hB : (0 : ℚ) < 2 ^ gridExp δ := by positivity
  have h1 := Int.lt_floor_add_one (x * 2 ^ gridExp δ)
  have h2 := inv_two_pow_gridExp_le hδ
  rw [lt_div_iff₀ hB]
  have h3 : δ * 2 ^ gridExp δ ≥ 1 := by
    rw [inv_le_iff_one_le_mul₀ hB] at h2; linarith
  nlinarith

lemma abs_roundDown_sub_le {x δ : ℚ} (hδ : 0 < δ) : |roundDown x δ - x| ≤ δ := by
  have h1 := roundDown_le x δ
  have h2 := sub_lt_roundDown (x := x) hδ
  rw [abs_le]; constructor <;> linarith

lemma roundDown_nonneg {x : ℚ} (hx : 0 ≤ x) (δ : ℚ) : 0 ≤ roundDown x δ := by
  unfold roundDown
  apply div_nonneg _ (by positivity)
  exact_mod_cast Int.floor_nonneg.mpr (by positivity)

/-- The rounded value is an integer over `2^{gridExp δ}` (its bit length is controlled). -/
lemma roundDown_eq (x δ : ℚ) :
    roundDown x δ = (⌊x * 2 ^ gridExp δ⌋ : ℚ) / 2 ^ gridExp δ := rfl

/-! ### Dyadic lower square root -/

/-- `lowerSqrt x tol = ⌊√⌊x 4^e⌋₊⌋ / 2^e` with `e = gridExp tol`. -/
def lowerSqrt (x tol : ℚ) : ℚ :=
  (Nat.sqrt ⌊x * ((2 : ℚ) ^ gridExp tol) ^ 2⌋₊ : ℚ) / 2 ^ gridExp tol

lemma lowerSqrt_nonneg (x tol : ℚ) : 0 ≤ lowerSqrt x tol := by
  unfold lowerSqrt; positivity

lemma lowerSqrt_le_sqrt {x : ℚ} (_hx : 0 ≤ x) (tol : ℚ) :
    (lowerSqrt x tol : ℝ) ≤ √(x : ℝ) := by
  unfold lowerSqrt
  set B : ℚ := 2 ^ gridExp tol with hB
  set N := ⌊x * B ^ 2⌋₊
  have hB0 : (0 : ℚ) < B := by positivity
  have hN : (N : ℚ) ≤ x * B ^ 2 := Nat.floor_le (by positivity)
  have hs : ((Nat.sqrt N : ℕ) : ℚ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have key : ((Nat.sqrt N : ℚ) / B) ^ 2 ≤ x := by
    rw [div_pow, div_le_iff₀ (by positivity)]; linarith
  have key' : (((Nat.sqrt N : ℚ) / B : ℚ) : ℝ) ^ 2 ≤ (x : ℝ) := by exact_mod_cast key
  exact Real.le_sqrt_of_sq_le key'

lemma sqrt_sub_lowerSqrt_le {x tol : ℚ} (_hx : 0 ≤ x) (htol : 0 < tol) :
    √(x : ℝ) - (lowerSqrt x tol : ℝ) ≤ tol := by
  unfold lowerSqrt
  set B : ℚ := 2 ^ gridExp tol with hB
  set N := ⌊x * B ^ 2⌋₊
  have hB0 : (0 : ℚ) < B := by positivity
  have hN : x * B ^ 2 < (N : ℚ) + 1 := Nat.lt_floor_add_one _
  have hs : (N : ℚ) + 1 ≤ ((Nat.sqrt N : ℚ) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' N
    have : N + 1 ≤ (Nat.sqrt N + 1) ^ 2 := this
    exact_mod_cast this
  have key : x < (((Nat.sqrt N : ℚ) + 1) / B) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]; linarith
  have key' : (x : ℝ) < ((((Nat.sqrt N : ℚ) + 1) / B : ℚ) : ℝ) ^ 2 := by exact_mod_cast key
  have hpos : (0 : ℝ) < ((((Nat.sqrt N : ℚ) + 1) / B : ℚ) : ℝ) := by
    have : (0 : ℚ) < ((Nat.sqrt N : ℚ) + 1) / B := by positivity
    exact_mod_cast this
  have h1 : √(x : ℝ) < ((((Nat.sqrt N : ℚ) + 1) / B : ℚ) : ℝ) := (Real.sqrt_lt' hpos).mpr key'
  have h2 : ((Nat.sqrt N : ℚ) + 1) / B = (Nat.sqrt N : ℚ) / B + B⁻¹ := by
    field_simp
  have h3 : B⁻¹ ≤ tol := inv_two_pow_gridExp_le htol
  have h3' : ((B⁻¹ : ℚ) : ℝ) ≤ (tol : ℝ) := by exact_mod_cast h3
  rw [h2] at h1
  push_cast at h1 h3' ⊢
  linarith

/-! ### The two series over `ℚ` -/

/-- `C(x) = ∑_{r ≤ m} x^{2r}/(2r)!`, evaluated exactly. -/
def CpolyQ (m : ℕ) (x : ℚ) : ℚ := ∑ r ∈ range (m + 1), x ^ (2 * r) / ((2 * r)! : ℚ)

/-- `S(x) = ∑_{r ≤ m} x^{2r+1}/(2r+1)!`, evaluated exactly. -/
def SpolyQ (m : ℕ) (x : ℚ) : ℚ := ∑ r ∈ range (m + 1), x ^ (2 * r + 1) / ((2 * r + 1)! : ℚ)

@[simp, norm_cast] lemma CpolyQ_cast (m : ℕ) (x : ℚ) : ((CpolyQ m x : ℚ) : ℝ) = Cpoly m x := by
  simp [CpolyQ, Cpoly]

@[simp, norm_cast] lemma SpolyQ_cast (m : ℕ) (x : ℚ) : ((SpolyQ m x : ℚ) : ℝ) = Spoly m x := by
  simp [SpolyQ, Spoly]

lemma one_le_CpolyQ (m : ℕ) (x : ℚ) : 1 ≤ CpolyQ m x := by
  have h := one_le_Cpoly m (x : ℝ)
  rw [← CpolyQ_cast] at h
  exact_mod_cast h

lemma CpolyQ_pos (m : ℕ) (x : ℚ) : 0 < CpolyQ m x := lt_of_lt_of_le one_pos (one_le_CpolyQ m x)

/-! ### The truncation order -/

/-- A series order for tolerance `tol`: `4 + 2 gridExp tol` (see the deviation note). -/
def truncOrder (tol : ℚ) : ℕ := 4 + 2 * gridExp tol

/-- The series order is at most `4 + 2 size ⌈1/tol⌉₊`. -/
lemma truncOrder_le_size (tol : ℚ) : truncOrder tol ≤ 4 + 2 * Nat.size ⌈tol⁻¹⌉₊ := by
  have := gridExp_le_size tol
  unfold truncOrder; omega

lemma orderOK_truncOrder {tol : ℚ} (h : 0 < tol) : OrderOK (truncOrder tol) (tol : ℝ) := by
  refine ⟨by unfold truncOrder; omega, ?_⟩
  unfold truncOrder
  set e := gridExp tol
  have h1 : ((2 : ℝ) ^ e)⁻¹ ≤ (tol : ℝ) := inv_two_pow_gridExp_le_real h
  have h2 : (2 / 3 : ℝ) ^ (4 + 2 * e) = (16 / 81) * ((4 / 9 : ℝ) ^ e) := by
    rw [pow_add, pow_mul]; norm_num
  have h3 : (4 / 9 : ℝ) ^ e ≤ ((2 : ℝ) ^ e)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) e
  have h0 : (0 : ℝ) ≤ (4 / 9 : ℝ) ^ e := by positivity
  rw [h2]
  nlinarith

/-- The grid is not too fine, in rational form: `2^{gridExp tol} ≤ 2/tol` for `0 < tol ≤ 2`. -/
lemma two_pow_gridExp_le_two_div {tol : ℚ} (h0 : 0 < tol) (h2 : tol ≤ 2) :
    (2 : ℚ) ^ gridExp tol ≤ 2 / tol := by
  unfold gridExp
  set x := ⌈tol⁻¹⌉₊ with hx
  rcases Nat.lt_or_ge 1 x with h1 | h1
  · have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
    rw [Nat.pred_eq_sub_one] at h
    have hp : 1 ≤ Nat.clog 2 x := Nat.clog_pos (by norm_num) h1
    have e : (2 : ℚ) ^ Nat.clog 2 x = 2 ^ (Nat.clog 2 x - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    have hlt : 2 ^ (Nat.clog 2 x - 1) + 1 ≤ x := h
    have hlt' : ((2 ^ (Nat.clog 2 x - 1) + 1 : ℕ) : ℚ) ≤ (x : ℚ) := by exact_mod_cast hlt
    have hc : (x : ℚ) < tol⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast at hlt'
    have hA : (2 : ℚ) ^ (Nat.clog 2 x - 1) < tol⁻¹ := by linarith
    have hA' := mul_lt_mul_of_pos_right hA h0
    rw [inv_mul_cancel₀ h0.ne'] at hA'
    rw [e, le_div_iff₀ h0]
    linarith
  · rw [Nat.clog_of_right_le_one h1, pow_zero, le_div_iff₀ h0]
    linarith

/-- **Size of the closed-form order**: `2^{truncOrder tol} ≤ 64/tol²` for `0 < tol ≤ 2`. -/
lemma two_pow_truncOrder_le {tol : ℚ} (h0 : 0 < tol) (h2 : tol ≤ 2) :
    (2 : ℚ) ^ truncOrder tol ≤ 64 / tol ^ 2 := by
  have h := two_pow_gridExp_le_two_div h0 h2
  have hpos : (0 : ℚ) ≤ 2 ^ gridExp tol := by positivity
  unfold truncOrder
  rw [pow_add, pow_mul']
  calc (2 : ℚ) ^ 4 * ((2 : ℚ) ^ gridExp tol) ^ 2 ≤ 2 ^ 4 * (2 / tol) ^ 2 := by gcongr
    _ = 64 / tol ^ 2 := by ring

/-- **Size of the closed-form order**, logarithmic form:
`truncOrder tol ≤ 2 log₂(1/tol) + 6` for `0 < tol ≤ 2`. -/
theorem truncOrder_le_logb {tol : ℚ} (h0 : 0 < tol) (h2 : tol ≤ 2) :
    (truncOrder tol : ℝ) ≤ 2 * Real.logb 2 (tol : ℝ)⁻¹ + 6 := by
  have hP := two_pow_truncOrder_le h0 h2
  have hP' : (2 : ℝ) ^ truncOrder tol ≤ 64 / (tol : ℝ) ^ 2 := by exact_mod_cast hP
  have ht : (0 : ℝ) < tol := by exact_mod_cast h0
  have hlog : Real.logb 2 (64 / (tol : ℝ) ^ 2) = 2 * Real.logb 2 (tol : ℝ)⁻¹ + 6 := by
    rw [show (64 : ℝ) / (tol : ℝ) ^ 2 = (tol : ℝ)⁻¹ ^ 2 * (2 : ℝ) ^ 6 by ring,
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    push_cast; ring
  rw [← hlog, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
  exact hP'

/-! ### The paper's order: the least admissible one -/

/-- Linear search: the first `m' ∈ [m, m + k]` with `4(2/3)^{m'} ≤ tol` (`m + k` if none);
at most `k + 1` rational tests. -/
def orderSearch (tol : ℚ) : ℕ → ℕ → ℕ
  | m, 0 => m
  | m, k + 1 => if 4 * (2 / 3 : ℚ) ^ m ≤ tol then m else orderSearch tol (m + 1) k

/-- **The paper's series order**: the least `m ≥ 4` with `4(2/3)^m ≤ tol`
(`leastOrder_isLeast`), searched in `[4, truncOrder tol]`. -/
def leastOrder (tol : ℚ) : ℕ := orderSearch tol 4 (2 * gridExp tol)

lemma le_orderSearch (tol : ℚ) : ∀ m k, m ≤ orderSearch tol m k
  | m, 0 => le_rfl
  | m, k + 1 => by
    simp only [orderSearch]
    split_ifs
    · exact le_rfl
    · exact (Nat.le_succ m).trans (le_orderSearch tol (m + 1) k)

lemma orderSearch_le (tol : ℚ) : ∀ m k, orderSearch tol m k ≤ m + k
  | m, 0 => le_rfl
  | m, k + 1 => by
    simp only [orderSearch]
    split_ifs
    · omega
    · have := orderSearch_le tol (m + 1) k; omega

lemma orderSearch_ok (tol : ℚ) : ∀ m k, 4 * (2 / 3 : ℚ) ^ (m + k) ≤ tol →
    4 * (2 / 3 : ℚ) ^ (orderSearch tol m k) ≤ tol
  | m, 0, h => by simpa [orderSearch] using h
  | m, k + 1, h => by
    simp only [orderSearch]
    split_ifs with hc
    · exact hc
    · exact orderSearch_ok tol (m + 1) k (by rw [show m + 1 + k = m + (k + 1) by omega]; exact h)

/-- Every order skipped by the search fails the test. -/
lemma lt_of_lt_orderSearch (tol : ℚ) : ∀ m k m', m ≤ m' → m' < orderSearch tol m k →
    tol < 4 * (2 / 3 : ℚ) ^ m'
  | m, 0, m', h1, h2 => by simp only [orderSearch] at h2; omega
  | m, k + 1, m', h1, h2 => by
    simp only [orderSearch] at h2
    split_ifs at h2 with hc
    · omega
    · rcases eq_or_lt_of_le h1 with e | e
      · subst e; exact not_le.mp hc
      · exact lt_of_lt_orderSearch tol (m + 1) k m' e h2

lemma leastOrder_eq (tol : ℚ) : leastOrder tol = orderSearch tol 4 (2 * gridExp tol) := rfl

lemma four_le_leastOrder (tol : ℚ) : 4 ≤ leastOrder tol := le_orderSearch tol 4 _

lemma leastOrder_le_truncOrder (tol : ℚ) : leastOrder tol ≤ truncOrder tol :=
  orderSearch_le tol 4 _

lemma orderOK_leastOrder {tol : ℚ} (h : 0 < tol) : OrderOK (leastOrder tol) (tol : ℝ) := by
  have hT := (orderOK_truncOrder h).2
  have hT' : 4 * (2 / 3 : ℚ) ^ (truncOrder tol) ≤ tol := by
    have : ((4 * (2 / 3 : ℚ) ^ (truncOrder tol) : ℚ) : ℝ) ≤ (tol : ℝ) := by
      push_cast; exact hT
    exact_mod_cast this
  refine ⟨four_le_leastOrder tol, ?_⟩
  have h1 := orderSearch_ok tol 4 (2 * gridExp tol) hT'
  have h2 : ((4 * (2 / 3 : ℚ) ^ (leastOrder tol) : ℚ) : ℝ) ≤ (tol : ℝ) := by exact_mod_cast h1
  push_cast at h2
  exact h2

lemma leastOrder_le_of_orderOK {tol : ℚ} {m : ℕ} (hm : OrderOK m (tol : ℝ)) :
    leastOrder tol ≤ m := by
  by_contra hlt
  have h1 := lt_of_lt_orderSearch tol 4 (2 * gridExp tol) m hm.1 (not_le.mp hlt)
  have h2 : ((tol : ℚ) : ℝ) < ((4 * (2 / 3 : ℚ) ^ m : ℚ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  linarith [hm.2]

/-- `leastOrder tol` is exactly the paper's "least `m ≥ 4` with `4(2/3)^m ≤ τ`". -/
theorem leastOrder_isLeast {tol : ℚ} (h : 0 < tol) :
    IsLeast {m : ℕ | OrderOK m (tol : ℝ)} (leastOrder tol) :=
  ⟨orderOK_leastOrder h, fun _ hm => leastOrder_le_of_orderOK hm⟩

/-- Below the least order the condition fails: `4 < leastOrder tol` implies
`tol < 4(2/3)^{leastOrder tol − 1}`, i.e. `(3/2)^{leastOrder tol − 1} < 4/tol`. -/
lemma lt_four_mul_pow_pred_leastOrder {tol : ℚ} (h : 4 < leastOrder tol) :
    tol < 4 * (2 / 3 : ℚ) ^ (leastOrder tol - 1) := by
  have e := leastOrder_eq tol
  exact lt_of_lt_orderSearch tol 4 (2 * gridExp tol) _ (by omega) (by omega)

/-! ### The critical activity over `ℚ` -/

/-- `λ_c(d) = d^d/(d−1)^{d+1}` over `ℚ`. -/
def lamQ (d : ℕ) : ℚ := (d : ℚ) ^ d / ((d : ℚ) - 1) ^ (d + 1)

@[simp, norm_cast] lemma lamQ_cast (d : ℕ) : ((lamQ d : ℚ) : ℝ) = lamC d := by
  simp [lamQ, lamC]

lemma lamQ_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ lamQ d := by
  have h := (lamC_pos hd).le
  rw [← lamQ_cast] at h
  exact_mod_cast h

lemma lamQ_le_four {d : ℕ} (hd : 2 ≤ d) : lamQ d ≤ 4 := by
  have h := lamC_le_four hd
  rw [← lamQ_cast] at h
  exact_mod_cast h

/-- **The dyadic constant `b₀`** of §3.2: `b₀ ∈ [0, √λ]` within `tol` of `√λ`. -/
def b0Q (d : ℕ) (tol : ℚ) : ℚ := lowerSqrt (lamQ d) tol

theorem b0Q_spec {d : ℕ} (hd : 2 ≤ d) {tol : ℚ} (htol : 0 < tol) :
    0 ≤ (b0Q d tol : ℝ) ∧ (b0Q d tol : ℝ) ≤ √(lamC d) ∧ √(lamC d) - b0Q d tol ≤ tol := by
  have hl := lamQ_nonneg hd
  refine ⟨by exact_mod_cast lowerSqrt_nonneg _ _, ?_, ?_⟩
  · have := lowerSqrt_le_sqrt hl tol
    rwa [lamQ_cast] at this
  · have := sqrt_sub_lowerSqrt_le hl htol
    rwa [lamQ_cast] at this

/-! ### Projection onto an interval -/

/-- Projection onto `[lo, hi]`. -/
def clampQ (lo hi x : ℚ) : ℚ := max lo (min hi x)

lemma clampQ_mem {lo hi : ℚ} (h : lo ≤ hi) (x : ℚ) :
    lo ≤ clampQ lo hi x ∧ clampQ lo hi x ≤ hi := by
  unfold clampQ
  exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- The projection does not move a point away from any target in `[lo, hi]`. -/
lemma abs_clampQ_sub_le {lo hi : ℚ} (x : ℚ) {t : ℝ} (h1 : (lo : ℝ) ≤ t) (h2 : t ≤ hi) :
    |(clampQ lo hi x : ℝ) - t| ≤ |(x : ℝ) - t| := by
  unfold clampQ
  push_cast
  rcases le_total (x : ℝ) hi with hx | hx
  · rw [min_eq_right hx]
    rcases le_total (lo : ℝ) x with hl | hl
    · rw [max_eq_right hl]
    · rw [max_eq_left hl, abs_of_nonpos (by linarith : (lo : ℝ) - t ≤ 0),
        abs_of_nonpos (by linarith : (x : ℝ) - t ≤ 0)]
      linarith
  · rw [min_eq_left hx, max_eq_right (by linarith : (lo : ℝ) ≤ hi),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ hi - t),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - t)]
    linarith

/-! ### Bisection on `ℕ` -/

/-- `n` steps of bisection: keep `P lo` true and `P hi` false (or `hi` the right end). -/
def bisect (P : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if P ((lo + hi) / 2) then bisect P n ((lo + hi) / 2) hi
    else bisect P n lo ((lo + hi) / 2)

/-- **Bisection invariant.** Starting from `P lo`, `hi` bad (`P hi = false` or `hi = H`),
`lo < hi ≤ H`, and `hi − lo ≤ 2^n`, the result `r` satisfies `P r`, `r + 1` bad and
`r + 1 ≤ H`. -/
theorem bisect_spec (P : ℕ → Bool) (H : ℕ) : ∀ (n lo hi : ℕ), P lo = true →
    (hi = H ∨ P hi = false) → lo < hi → hi ≤ H → hi - lo ≤ 2 ^ n →
    P (bisect P n lo hi) = true ∧ (bisect P n lo hi + 1 = H ∨ P (bisect P n lo hi + 1) = false) ∧
      bisect P n lo hi + 1 ≤ H := by
  intro n
  induction n with
  | zero =>
    intro lo hi hlo hhi hlt hH hlen
    simp only [pow_zero] at hlen
    have e : hi = lo + 1 := by omega
    subst e
    exact ⟨hlo, hhi, hH⟩
  | succ n ih =>
    intro lo hi hlo hhi hlt hH hlen
    simp only [bisect]
    by_cases hc : hi ≤ lo + 1
    · rw [if_pos hc]
      have e : hi = lo + 1 := by omega
      subst e
      exact ⟨hlo, hhi, hH⟩
    · rw [if_neg hc]
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      by_cases hP : P ((lo + hi) / 2) = true
      · rw [if_pos hP]
        exact ih _ _ hP hhi (by omega) hH (by omega)
      · rw [if_neg hP]
        exact ih _ _ hlo (Or.inr (by simpa using hP)) (by omega) (by omega) (by omega)

end CriticalCounting.Walks.HardCore.Arith

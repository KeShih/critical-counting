import CriticalCounting.Walks.HardCore.Rows
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Walks/HardCore/CheckPoly: the two truncated series of §3.2

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.2,
paragraph "Two real polynomials" and the proof of (3.9).

> Take the least `m ≥ 4` with `4(2/3)^m ≤ τ`. Put `J = 2m + 1` and
> `C(x) = ∑_{r=0}^m x^{2r}/(2r)!`, `S(x) = ∑_{r=0}^m x^{2r+1}/(2r+1)!`.
> We have `|S(x) − sinh x| ≤ τ` for `|x| ≤ 2` and `|1/C(x) − sech x| ≤ τ` on the whole real line.
> Indeed on `|x| ≤ m/2` both series tails are bounded by `2(e/4)^{2m+2}` using `k! ≥ (k/e)^k`.
> Else `C(x) ≥ C(m/2) ≥ e^{m/2}/4` by the same estimate.
>
> (proof of (3.9)) For `j < J`, `|x|^j/j! ≤ 2 C(x)` by comparing each odd term with its two
> even neighbors. ... For `|p| ≤ 2`, use `C(p) < 4` ... For `|p| > 2`, `|S(p)| ≥ 10/3` and
> `|S(p)|/C(p) ≥ |p|/J` term by term.

## Main results (all for an arbitrary order `m`; `OrderOK m τ` is the paper's `m ≥ 4`,
`4(2/3)^m ≤ τ`)

* `one_le_Cpoly` : `1 ≤ C(x)` for every real `x`.
* `abs_Spoly_sub_sinh_le` : `OrderOK m τ → |x| ≤ 2 → |S(x) − sinh x| ≤ τ`.
* `abs_inv_Cpoly_sub_sech_le` : `OrderOK m τ → |C(x)⁻¹ − (cosh x)⁻¹| ≤ τ` for every real `x`.
* `pow_div_factorial_le_Cpoly` : `j ≤ 2m → |x|^j/j! ≤ C(x)`, hence
  `pow_div_factorial_le_two_Cpoly` : `|x|^j/j! ≤ 2 C(x)` (the paper's form).
* `abs_mul_Cpoly_le` : `|x| C(x) ≤ (2m+1) |S(x)|`, and `abs_div_le_abs_Spoly_div_Cpoly` :
  `|S(x)|/C(x) ≥ |x|/J`.
* `ten_thirds_le_abs_Spoly` : `1 ≤ m → 2 < |x| → 10/3 ≤ |S(x)|`.
* `Spoly_sub_ge` : `a ≤ b → b − a ≤ S(b) − S(a)` (`S' ≥ 1`), so `S` is strictly increasing;
  `Spoly_neg` (oddness), `Cpoly_neg`, `Cpoly_abs`, `Cpoly_mono_abs`, `Cpoly_le_cosh`,
  `abs_Spoly`.
* Tail bounds: `abs_cosh_sub_Cpoly_le`, `abs_sinh_sub_Spoly_le` :
  `|x| ≤ m + 3/2 → |cosh x − C(x)|, |sinh x − S(x)| ≤ 2|x|^{2m+2}/(2m+2)!`.

## Deviations

* The tail bound is taken from Mathlib's `Complex.exp_bound'` (`|e^x − ∑_{k<n} x^k/k!| ≤
  2|x|^n/n!` for `|x| ≤ (n+1)/2`), split into even and odd parts; then `k! ≥ (k/e)^k` gives
  `2(m/2)^{2m+2}/(2m+2)! ≤ 2(e/4)^{2m+2} ≤ (1/2)^m` on `|x| ≤ m/2`, and on `|x| ≤ 2` a direct
  induction gives `2·4^{m+1}/(2m+2)! ≤ 4(2/3)^m`.  For `|x| > m/2` we use
  `C(x) ≥ C(m/2) ≥ cosh(m/2) − (1/2)^m ≥ (3/2)^m/4` and then
  `0 ≤ 1/C(x) − sech x ≤ 1/C(x) ≤ 4(2/3)^m` (the lower bound because `C ≤ cosh`); no separate
  bound on `sech x` is used.  Same estimates as the paper, in a slightly different arrangement.
* `|x|^j/j! ≤ C(x)` is proved with constant `1` (the paper states `2`); both are recorded.
* The paper's `C(p) < 4` for `|p| ≤ 2` is replaced in `Check.lean` by the weaker
  `C(p) ≤ cosh 2 ≤ e² < 8`, which suffices there; `Cpoly_le_cosh` is the relevant fact here.
-/

open Finset Real
open scoped Nat

namespace CriticalCounting.Walks.HardCore

/-! ### Elementary algebra of `C` and `S` -/

lemma Cpoly_succ (m : ℕ) (x : ℝ) :
    Cpoly (m + 1) x = Cpoly m x + x ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) := by
  rw [Cpoly, Cpoly, sum_range_succ, show 2 * (m + 1) = 2 * m + 2 by ring]

lemma Spoly_succ (m : ℕ) (x : ℝ) :
    Spoly (m + 1) x = Spoly m x + x ^ (2 * m + 3) / ((2 * m + 3)! : ℝ) := by
  rw [Spoly, Spoly, sum_range_succ, show 2 * (m + 1) + 1 = 2 * m + 3 by ring]

lemma Cpoly_zero (x : ℝ) : Cpoly 0 x = 1 := by simp [Cpoly]

lemma Spoly_zero (x : ℝ) : Spoly 0 x = x := by simp [Spoly]

lemma Cpoly_term_nonneg (r : ℕ) (x : ℝ) : 0 ≤ x ^ (2 * r) / ((2 * r)! : ℝ) :=
  div_nonneg ((even_two_mul r).pow_nonneg x) (by positivity)

lemma Cpoly_neg (m : ℕ) (x : ℝ) : Cpoly m (-x) = Cpoly m x := by
  unfold Cpoly
  refine sum_congr rfl fun r _ => ?_
  rw [(even_two_mul r).neg_pow]

lemma Spoly_neg (m : ℕ) (x : ℝ) : Spoly m (-x) = -Spoly m x := by
  unfold Spoly
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [(odd_two_mul_add_one r).neg_pow, neg_div]

lemma Cpoly_abs (m : ℕ) (x : ℝ) : Cpoly m |x| = Cpoly m x := by
  rcases abs_choice x with h | h <;> rw [h]
  exact Cpoly_neg m x

/-- `C ≥ 1` on the whole real line. -/
lemma one_le_Cpoly (m : ℕ) (x : ℝ) : 1 ≤ Cpoly m x := by
  unfold Cpoly
  have h := single_le_sum (f := fun r => x ^ (2 * r) / ((2 * r)! : ℝ))
    (fun r _ => Cpoly_term_nonneg r x) (mem_range.mpr (Nat.succ_pos m))
  simpa using h

lemma Cpoly_pos (m : ℕ) (x : ℝ) : 0 < Cpoly m x := lt_of_lt_of_le one_pos (one_le_Cpoly m x)

lemma Cpoly_mono_nonneg (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Cpoly m a ≤ Cpoly m b := by
  unfold Cpoly
  refine sum_le_sum fun r _ => ?_
  gcongr

/-- `C` is increasing in `|x|`. -/
lemma Cpoly_mono_abs (m : ℕ) {x y : ℝ} (h : |x| ≤ |y|) : Cpoly m x ≤ Cpoly m y := by
  rw [← Cpoly_abs m x, ← Cpoly_abs m y]
  exact Cpoly_mono_nonneg m (abs_nonneg x) h

lemma Spoly_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Spoly m x :=
  sum_nonneg fun r _ => by positivity

/-- `S' ≥ 1`: `b − a ≤ S(b) − S(a)` for `a ≤ b`. -/
lemma Spoly_sub_ge (m : ℕ) {a b : ℝ} (hab : a ≤ b) : b - a ≤ Spoly m b - Spoly m a := by
  unfold Spoly
  rw [← sum_sub_distrib]
  have hnn : ∀ r ∈ range (m + 1), 0 ≤ b ^ (2 * r + 1) / ((2 * r + 1)! : ℝ) -
      a ^ (2 * r + 1) / ((2 * r + 1)! : ℝ) := by
    intro r _
    rw [← sub_div]
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr ((odd_two_mul_add_one r).strictMono_pow.monotone hab)
  have h := single_le_sum hnn (mem_range.mpr (Nat.succ_pos m))
  simpa using h

lemma Spoly_mono (m : ℕ) {a b : ℝ} (hab : a ≤ b) : Spoly m a ≤ Spoly m b := by
  have := Spoly_sub_ge m hab; linarith

lemma Spoly_strictMono (m : ℕ) : StrictMono (Spoly m) := by
  intro a b hab
  have := Spoly_sub_ge m hab.le; linarith

lemma Spoly_zero_arg (m : ℕ) : Spoly m 0 = 0 := by simp [Spoly]

lemma self_le_Spoly (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ≤ Spoly m x := by
  have := Spoly_sub_ge m hx; rw [Spoly_zero_arg] at this; linarith

lemma abs_Spoly (m : ℕ) (x : ℝ) : |Spoly m x| = Spoly m |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Spoly_nonneg m hx)]
  · rw [abs_of_neg hx]
    have h := Spoly_nonneg m (neg_nonneg.mpr hx.le)
    rw [Spoly_neg] at h ⊢
    rw [abs_of_nonpos (by linarith)]

/-- `|S(x)| ≥ 10/3` once `|x| > 2` (for `m ≥ 1`). -/
lemma ten_thirds_le_abs_Spoly {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 2 < |x|) :
    10 / 3 ≤ |Spoly m x| := by
  rw [abs_Spoly]
  set a := |x|
  have ha : 0 ≤ a := le_trans (by norm_num) hx.le
  have hsub : ({0, 1} : Finset ℕ) ⊆ range (m + 1) := by
    intro r hr; simp only [mem_insert, mem_singleton] at hr; simp only [mem_range]; omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun r => a ^ (2 * r + 1) / ((2 * r + 1)! : ℝ))
    hsub (fun r _ _ => by positivity)
  rw [sum_pair (by norm_num)] at h
  simp only [mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    mul_one] at h
  have h3 : ((3 : ℕ)! : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [show 2 + 1 = 3 by rfl, h3] at h
  change _ ≤ Spoly m a at h
  have : (2 : ℝ) ^ 3 < a ^ 3 := by gcongr
  nlinarith

/-- `|S(x)|/C(x) ≥ |x|/J` term by term: `|x| C(x) ≤ (2m+1) |S(x)|`. -/
lemma abs_mul_Cpoly_le (m : ℕ) (x : ℝ) :
    |x| * Cpoly m x ≤ (2 * m + 1) * |Spoly m x| := by
  rw [abs_Spoly, ← Cpoly_abs]
  set a := |x|
  have ha : 0 ≤ a := abs_nonneg x
  unfold Cpoly Spoly
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr' : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hf : (0 : ℝ) < (2 * r)! := by positivity
  have hle : (2 * (r : ℝ) + 1) ≤ 2 * m + 1 := by
    have : (r : ℝ) ≤ m := by exact_mod_cast hr'
    linarith
  have hp : 0 ≤ a ^ (2 * r) := pow_nonneg ha _
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hf (by positivity)]
  have : a * a ^ (2 * r) * ((2 * r + 1) * (2 * r)!) ≤
      (2 * m + 1) * (a ^ (2 * r) * a) * (2 * r)! := by
    have h0 : 0 ≤ a * a ^ (2 * r) * (2 * r)! := by positivity
    nlinarith
  linarith

/-- The division form: `|S(x)|/C(x) ≥ |x|/J`, `J = 2m + 1`. -/
lemma abs_div_le_abs_Spoly_div_Cpoly (m : ℕ) (x : ℝ) :
    |x| / (2 * m + 1) ≤ |Spoly m x| / Cpoly m x := by
  have hC : 0 < Cpoly m x := Cpoly_pos m x
  rw [div_le_div_iff₀ (by positivity) hC]
  have := abs_mul_Cpoly_le m x
  linarith

/-- For `j ≤ 2m`, `|x|^j/j! ≤ C(x)` (each odd term is at most the sum of its two even
neighbours). -/
lemma pow_div_factorial_le_Cpoly {m j : ℕ} (hj : j ≤ 2 * m) (x : ℝ) :
    |x| ^ j / (j ! : ℝ) ≤ Cpoly m x := by
  rw [← Cpoly_abs]
  set a := |x|
  have ha : 0 ≤ a := abs_nonneg x
  have hnn : ∀ r ∈ range (m + 1), 0 ≤ a ^ (2 * r) / ((2 * r)! : ℝ) :=
    fun r _ => Cpoly_term_nonneg r a
  rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [show j = 2 * r by omega]
    exact single_le_sum hnn (mem_range.mpr (by omega))
  · -- j = 2r + 1 with r + 1 ≤ m
    subst hr
    have hsub : ({r, r + 1} : Finset ℕ) ⊆ range (m + 1) := by
      intro k hk; simp only [mem_insert, mem_singleton] at hk; simp only [mem_range]; omega
    have h := sum_le_sum_of_subset_of_nonneg (f := fun r => a ^ (2 * r) / ((2 * r)! : ℝ))
      hsub (fun k _ _ => Cpoly_term_nonneg k a)
    rw [sum_pair (by omega)] at h
    refine le_trans ?_ h
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, Nat.factorial_succ (2 * r + 1),
      Nat.factorial_succ (2 * r)]
    push_cast
    have hf : (0 : ℝ) < (2 * r)! := by positivity
    have hp : 0 ≤ a ^ (2 * r) := pow_nonneg ha _
    rw [pow_succ, pow_succ, pow_succ]
    -- divide everything by a^(2r)/(2r)!
    have key : a * (2 * (r : ℝ) + 1 + 1) ≤ (2 * r + 1) * (2 * r + 1 + 1) + a * a := by
      nlinarith [sq_nonneg (a - (r + 1)), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have e1 : a ^ (2 * r) * a / ((2 * r + 1) * (2 * r)! : ℝ) =
        a ^ (2 * r) / (2 * r)! * (a * (2 * r + 1 + 1)) / ((2 * r + 1) * (2 * r + 1 + 1)) := by
      field_simp
    have e2 : a ^ (2 * r) / (2 * r)! + a ^ (2 * r) * a * a /
        ((2 * r + 1 + 1) * ((2 * r + 1) * (2 * r)!) : ℝ) =
        a ^ (2 * r) / (2 * r)! * ((2 * r + 1) * (2 * r + 1 + 1) + a * a) /
          ((2 * r + 1) * (2 * r + 1 + 1)) := by
      field_simp
    rw [e1, e2]
    gcongr

lemma pow_div_factorial_le_two_Cpoly {m j : ℕ} (hj : j ≤ 2 * m) (x : ℝ) :
    |x| ^ j / (j ! : ℝ) ≤ 2 * Cpoly m x := by
  have := pow_div_factorial_le_Cpoly hj x
  have := Cpoly_pos m x
  linarith

/-- `C(x) ≤ cosh x` (nonnegative tail). -/
lemma Cpoly_le_cosh (m : ℕ) (x : ℝ) : Cpoly m x ≤ cosh x :=
  sum_le_hasSum (range (m + 1)) (fun r _ => Cpoly_term_nonneg r x) (Real.hasSum_cosh x)

/-! ### Tails -/

/-- Real form of `Complex.exp_bound'`. -/
lemma abs_exp_sub_sum_le {x : ℝ} {n : ℕ} (hx : |x| / (n.succ : ℝ) ≤ 1 / 2) :
    |exp x - ∑ k ∈ range n, x ^ k / (k ! : ℝ)| ≤ |x| ^ n / (n ! : ℝ) * 2 := by
  have hxc : ‖(x : ℂ)‖ / (n.succ : ℝ) ≤ 1 / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.exp_bound' hxc
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  have e : Complex.exp (x : ℂ) - ∑ k ∈ range n, (x : ℂ) ^ k / (k ! : ℂ) =
      ((exp x - ∑ k ∈ range n, x ^ k / (k ! : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

lemma sum_range_even_add_odd (m : ℕ) (x : ℝ) :
    ∑ k ∈ range (2 * m + 2), x ^ k / (k ! : ℝ) = Cpoly m x + Spoly m x := by
  induction m with
  | zero => simp [Cpoly, Spoly, sum_range_succ]
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      Cpoly_succ, Spoly_succ, show 2 * m + 2 + 1 = 2 * m + 3 by ring]
    ring

/-- The cosine-type tail: `|cosh x − C(x)| ≤ 2|x|^{2m+2}/(2m+2)!` for `|x| ≤ m + 3/2`. -/
lemma abs_cosh_sub_Cpoly_le (m : ℕ) {x : ℝ} (hx : |x| ≤ m + 3 / 2) :
    |cosh x - Cpoly m x| ≤ 2 * |x| ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) := by
  have hn : |x| / ((2 * m + 2).succ : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  have hn' : |-x| / ((2 * m + 2).succ : ℝ) ≤ 1 / 2 := by rwa [abs_neg]
  have h1 := abs_exp_sub_sum_le hn
  have h2 := abs_exp_sub_sum_le hn'
  rw [sum_range_even_add_odd] at h1 h2
  rw [Cpoly_neg, Spoly_neg, abs_neg] at h2
  have e : cosh x - Cpoly m x = ((exp x - (Cpoly m x + Spoly m x)) +
      (exp (-x) - (Cpoly m x + -Spoly m x))) / 2 := by
    rw [cosh_eq]; ring
  rw [e, abs_div, abs_two]
  have := abs_add_le (exp x - (Cpoly m x + Spoly m x)) (exp (-x) - (Cpoly m x + -Spoly m x))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have e2 : 2 * |x| ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) * 2 =
      |x| ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) * 2 + |x| ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) * 2 := by
    ring
  rw [e2]
  linarith

/-- The sine-type tail: `|sinh x − S(x)| ≤ 2|x|^{2m+2}/(2m+2)!` for `|x| ≤ m + 3/2`. -/
lemma abs_sinh_sub_Spoly_le (m : ℕ) {x : ℝ} (hx : |x| ≤ m + 3 / 2) :
    |sinh x - Spoly m x| ≤ 2 * |x| ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) := by
  have hn : |x| / ((2 * m + 2).succ : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  have hn' : |-x| / ((2 * m + 2).succ : ℝ) ≤ 1 / 2 := by rwa [abs_neg]
  have h1 := abs_exp_sub_sum_le hn
  have h2 := abs_exp_sub_sum_le hn'
  rw [sum_range_even_add_odd] at h1 h2
  rw [Cpoly_neg, Spoly_neg, abs_neg] at h2
  have e : sinh x - Spoly m x = ((exp x - (Cpoly m x + Spoly m x)) -
      (exp (-x) - (Cpoly m x + -Spoly m x))) / 2 := by
    rw [sinh_eq]; ring
  rw [e, abs_div, abs_two]
  have := abs_sub (exp x - (Cpoly m x + Spoly m x)) (exp (-x) - (Cpoly m x + -Spoly m x))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have e2 : 2 * |x| ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) * 2 =
      |x| ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) * 2 + |x| ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) * 2 := by
    ring
  rw [e2]
  linarith

/-- On `|x| ≤ 2`: `2 · 2^{2m+2}/(2m+2)! ≤ 4 (2/3)^m`. -/
lemma tail_two_le (m : ℕ) :
    2 * (2 : ℝ) ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) ≤ 4 * (2 / 3 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hf : (0 : ℝ) < (2 * m + 2)! := by positivity
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have e : 2 * (2 : ℝ) ^ (2 * (m + 1) + 2) / ((2 * (m + 1) + 2)! : ℝ) =
        (2 * (2 : ℝ) ^ (2 * m + 2) / (2 * m + 2)!) * (4 / ((2 * m + 4) * (2 * m + 3))) := by
      rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ, pow_succ, pow_succ]
      push_cast
      field_simp
      ring
    rw [e]
    have hq : 4 / ((2 * (m : ℝ) + 4) * (2 * m + 3)) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    calc (2 * (2 : ℝ) ^ (2 * m + 2) / (2 * m + 2)!) * (4 / ((2 * m + 4) * (2 * m + 3)))
        ≤ (4 * (2 / 3 : ℝ) ^ m) * (2 / 3) := by
          apply mul_le_mul ih hq (by positivity) (by positivity)
      _ = 4 * (2 / 3 : ℝ) ^ (m + 1) := by ring

/-- `k! ≥ (k/e)^k`, in the form `k^k / k! ≤ e^k`. -/
lemma pow_self_div_factorial_le (k : ℕ) : (k : ℝ) ^ k / (k ! : ℝ) ≤ exp 1 ^ k := by
  rw [← exp_nat_mul, mul_one]
  exact pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k

/-- On `|x| ≤ m/2`: `2 (m/2)^{2m+2}/(2m+2)! ≤ 2(e/4)^{2m+2} ≤ (1/2)^m`. -/
lemma tail_half_le (m : ℕ) :
    2 * ((m : ℝ) / 2) ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
  set k := 2 * m + 2 with hk
  have hkpos : (0 : ℝ) < k := by positivity
  have hfac := pow_self_div_factorial_le k
  have hf : (0 : ℝ) < (k ! : ℝ) := by positivity
  -- (m/2)^k ≤ (k/4)^k
  have hm4 : (m : ℝ) / 2 ≤ (k : ℝ) / 4 := by
    rw [hk]; push_cast; linarith
  have h1 : ((m : ℝ) / 2) ^ k ≤ ((k : ℝ) / 4) ^ k := by
    gcongr
  have h2 : ((k : ℝ) / 4) ^ k / (k ! : ℝ) ≤ (exp 1 / 4) ^ k := by
    rw [div_pow, div_pow, div_div, mul_comm ((4 : ℝ) ^ k), ← div_div]
    gcongr
  have he : exp 1 < 2.7182818286 := exp_one_lt_d9
  have he0 : 0 < exp 1 := exp_pos 1
  have h3 : (exp 1 / 4) ^ k = ((exp 1 / 4) ^ 2) ^ (m + 1) := by
    rw [← pow_mul, hk]; ring_nf
  have h4 : (exp 1 / 4) ^ 2 ≤ 1 / 2 := by
    rw [div_pow]; nlinarith
  calc 2 * ((m : ℝ) / 2) ^ k / (k ! : ℝ) ≤ 2 * (((k : ℝ) / 4) ^ k / (k ! : ℝ)) := by
        rw [mul_div_assoc]; gcongr
    _ ≤ 2 * (exp 1 / 4) ^ k := by gcongr
    _ = 2 * ((exp 1 / 4) ^ 2) ^ (m + 1) := by rw [h3]
    _ ≤ 2 * (1 / 2) ^ (m + 1) := by gcongr
    _ = (1 / 2) ^ m := by rw [pow_succ]; ring

/-! ### The two polynomial estimates of §3.2 -/

lemma OrderOK.tau_pos {m : ℕ} {τ : ℝ} (hm : OrderOK m τ) : 0 < τ :=
  lt_of_lt_of_le (by positivity) hm.2

/-- **`|S(x) − sinh x| ≤ τ` for `|x| ≤ 2`.** -/
theorem abs_Spoly_sub_sinh_le {m : ℕ} {τ : ℝ} (hm : OrderOK m τ) {x : ℝ} (hx : |x| ≤ 2) :
    |Spoly m x - sinh x| ≤ τ := by
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm.1
  rw [abs_sub_comm]
  calc |sinh x - Spoly m x| ≤ 2 * |x| ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) :=
        abs_sinh_sub_Spoly_le m (by linarith)
    _ ≤ 2 * (2 : ℝ) ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) := by gcongr
    _ ≤ 4 * (2 / 3 : ℝ) ^ m := tail_two_le m
    _ ≤ τ := hm.2

/-- `cosh y ≥ e^{|y|}/2`. -/
lemma half_exp_abs_le_cosh (y : ℝ) : exp |y| / 2 ≤ cosh y := by
  rw [← cosh_abs, cosh_eq]
  have := exp_pos (-|y|)
  linarith

/-- `e^{m/2} ≥ (3/2)^m`. -/
lemma three_halves_pow_le_exp (m : ℕ) : (3 / 2 : ℝ) ^ m ≤ exp ((m : ℝ) / 2) := by
  have h : (3 / 2 : ℝ) ≤ exp (1 / 2) := by
    have := add_one_le_exp (1 / 2 : ℝ); linarith
  calc (3 / 2 : ℝ) ^ m ≤ exp (1 / 2) ^ m := by gcongr
    _ = exp ((m : ℝ) / 2) := by rw [← exp_nat_mul]; ring_nf

/-- **`|1/C(x) − sech x| ≤ τ` on the whole real line.** -/
theorem abs_inv_Cpoly_sub_sech_le {m : ℕ} {τ : ℝ} (hm : OrderOK m τ) (x : ℝ) :
    |(Cpoly m x)⁻¹ - (cosh x)⁻¹| ≤ τ := by
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm.1
  have hC := one_le_Cpoly m x
  have hch := one_le_cosh x
  have hCc := Cpoly_le_cosh m x
  -- the difference is `(cosh x − C x)/(C x cosh x) ≥ 0`
  have hdiff : (Cpoly m x)⁻¹ - (cosh x)⁻¹ = (cosh x - Cpoly m x) / (Cpoly m x * cosh x) := by
    field_simp
  have hnn : 0 ≤ (Cpoly m x)⁻¹ - (cosh x)⁻¹ := by
    rw [hdiff]; apply div_nonneg (by linarith) (by positivity)
  rw [abs_of_nonneg hnn]
  rcases le_or_gt |x| ((m : ℝ) / 2) with hx | hx
  · -- small `x`: the tail
    have htail := abs_cosh_sub_Cpoly_le m (x := x) (by linarith)
    rw [abs_of_nonneg (by linarith)] at htail
    calc (Cpoly m x)⁻¹ - (cosh x)⁻¹ = (cosh x - Cpoly m x) / (Cpoly m x * cosh x) := hdiff
      _ ≤ cosh x - Cpoly m x := by
          apply div_le_self (by linarith); nlinarith
      _ ≤ 2 * |x| ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) := htail
      _ ≤ 2 * ((m : ℝ) / 2) ^ (2 * m + 2) / ((2 * m + 2)! : ℝ) := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ m := tail_half_le m
      _ ≤ 4 * (2 / 3 : ℝ) ^ m := by
          have : (1 / 2 : ℝ) ^ m ≤ (2 / 3) ^ m :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) m
          have : 0 ≤ (2 / 3 : ℝ) ^ m := by positivity
          linarith
      _ ≤ τ := hm.2
  · -- large `x`: `1/C(x) ≤ 1/C(m/2)` and `C(m/2) ≥ (3/2)^m / 4`
    have hy : |((m : ℝ) / 2)| ≤ |x| := by
      rw [abs_of_nonneg (by positivity)]; exact hx.le
    have hCm := Cpoly_mono_abs m hy
    have htail := abs_cosh_sub_Cpoly_le m (x := (m : ℝ) / 2)
      (by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)] at htail
    have hth := tail_half_le m
    have hcm := half_exp_abs_le_cosh ((m : ℝ) / 2)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)] at hcm
    have h32 := three_halves_pow_le_exp m
    have hhalf : (1 / 2 : ℝ) ^ m ≤ 1 / 16 := by
      calc (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm.1
        _ = 1 / 16 := by norm_num
    have h32m : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    -- C(x) ≥ (3/2)^m / 4
    have hClow : (3 / 2 : ℝ) ^ m / 4 ≤ Cpoly m x := by
      have := abs_le.mp htail
      linarith [this.1]
    have hP : 0 < (3 / 2 : ℝ) ^ m := by positivity
    have hinv : (Cpoly m x)⁻¹ ≤ 4 * (2 / 3 : ℝ) ^ m := by
      rw [inv_le_comm₀ (by linarith) (by positivity)]
      calc (4 * (2 / 3 : ℝ) ^ m)⁻¹ = (3 / 2 : ℝ) ^ m / 4 := by
            rw [mul_inv, ← inv_pow, inv_div]; ring
        _ ≤ Cpoly m x := hClow
    have : 0 < (cosh x)⁻¹ := inv_pos.mpr (cosh_pos x)
    linarith [hm.2]

end CriticalCounting.Walks.HardCore

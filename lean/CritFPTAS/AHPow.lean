import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# APPROXHYP node R10 (POW): `|1+z|^p ≤ 1 + p Re z + C_p (|z|² + |z|^p)`

Design: `formalization/reports/APPROXHYP-design.md` §2.3 R10, §5 (second wave).

Source: `proof/readout.md:64–68`:

> Applying `|1+z|^p ≤ 1 + p Re z + C_p(|z|² + |z|^p)`, `p ≥ 2`, and (R19)–(R21), the product
> `S = ∏_a (1+z_a)` has masked live `p₀`-norm at most `e^{O(L)}`, reducing `t₀` as needed.

and `proof/readout.md:102` ("Thus the conditional expectation of `|1+w_j|^p` is at most
`exp(C_p t₀² R_j^0)`").  V3 M8 verified the inequality (Taylor on `|z| ≤ 1/2`, crude bound
otherwise); the empirical constants grow very fast with `p` (`C_4 ≈ 6.7`, `C_40 ≈ 5.5e11`), which is
legitimate because `p` is fixed before everything that uses `C_p` (design §4.1 item 3, P3).

## Statements (frozen)

* `one_add_rpow_le` — the pointwise inequality, the constant `C_p` before `z` (real exponent
  `p ≥ 2`, `Real.rpow`).
* `expect_one_add_rpow_le` — its use under a conditional expectation (`readout.md:64–68, 102`): on
  any finite probability space, `E|1+Z|^p ≤ exp(p |E Z| + C_p E(|Z|² + |Z|^p))`, with the same kind
  of constant fixed before the space.  This is the per-factor step of the supermartingale and
  product bounds of RD8/RD9 (`|E z_a|`, `E|z_a|²`, `E|z_a|^{p₀}` are the three terms of (R21)).

Nothing here is reused from earlier files; Mathlib only.
-/

namespace CritFPTAS.AH

open Finset

/-! ## Helpers (proved, not frozen) -/

/-- `(1+a)^m ≤ 1 + m a + B a²` for `a ∈ [-1, 2]` (induction on `m`). -/
theorem pow_one_add_le_quad (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, -1 ≤ a → a ≤ 2 → (1 + a) ^ m ≤ 1 + m * a + B * a ^ 2 := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun a _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨3 * B + m, by positivity, fun a ha1 ha2 => ?_⟩
    have h1 : 0 ≤ 1 + a := by linarith
    have hm := h a ha1 ha2
    have ha3 : a ^ 3 ≤ 2 * a ^ 2 := by nlinarith [sq_nonneg a]
    have hmn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc (1 + a) ^ (m + 1) = (1 + a) * (1 + a) ^ m := by ring
      _ ≤ (1 + a) * (1 + m * a + B * a ^ 2) := mul_le_mul_of_nonneg_left hm h1
      _ = 1 + (m + 1) * a + (m + B) * a ^ 2 + B * a ^ 3 := by ring
      _ ≤ 1 + (m + 1) * a + (m + B) * a ^ 2 + B * (2 * a ^ 2) := by gcongr
      _ = 1 + ((m + 1 : ℕ) : ℝ) * a + (3 * B + m) * a ^ 2 := by push_cast; ring

/-- `e^u ≤ 1 + u + K u²` on every bounded interval `|u| ≤ U`. -/
theorem exp_le_quad (U : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, |u| ≤ U → Real.exp u ≤ 1 + u + K * u ^ 2 := by
  set m : ℕ := ⌈U⌉₊ + 1 with hm
  obtain ⟨B, hB, hpow⟩ := pow_one_add_le_quad m
  refine ⟨1 + 4 * B, by positivity, fun u hu => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈U⌉₊]
  have hmpos : (0 : ℝ) < m := by linarith
  have hUm : U ≤ m := by
    rw [hm]; push_cast; linarith [Nat.le_ceil U]
  set v := u / m with hv
  have hvabs : |v| ≤ 1 := by
    rw [hv, abs_div, abs_of_pos hmpos, div_le_one hmpos]
    linarith
  have hexpv : Real.exp v ≤ 1 + v + v ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le hvabs
    linarith [(abs_le.1 this).2]
  have hv1 : -1 ≤ v := (abs_le.1 hvabs).1
  have hv2 : v ≤ 1 := (abs_le.1 hvabs).2
  have ha1 : -1 ≤ v + v ^ 2 := by nlinarith [sq_nonneg (v + 1 / 2)]
  have ha2 : v + v ^ 2 ≤ 2 := by nlinarith
  have hu : u = m * v := by rw [hv]; field_simp
  have hexpu : Real.exp u = Real.exp v ^ m := by
    rw [← Real.exp_nat_mul, hu]
  have hstep : Real.exp v ^ m ≤ (1 + (v + v ^ 2)) ^ m :=
    pow_le_pow_left₀ (Real.exp_pos v).le (by linarith) m
  have hq := hpow (v + v ^ 2) ha1 ha2
  have hsq : (v + v ^ 2) ^ 2 ≤ 4 * v ^ 2 := by nlinarith [sq_nonneg v]
  have hvu : v ^ 2 ≤ u ^ 2 := by
    rw [hu, mul_pow]
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg v)]
  have hmv : (m : ℝ) * v ^ 2 ≤ u ^ 2 := by
    rw [hu, mul_pow]
    have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg v]
  rw [hexpu]
  calc Real.exp v ^ m ≤ (1 + (v + v ^ 2)) ^ m := hstep
    _ ≤ 1 + m * (v + v ^ 2) + B * (v + v ^ 2) ^ 2 := hq
    _ ≤ 1 + m * (v + v ^ 2) + B * (4 * v ^ 2) := by gcongr
    _ = 1 + m * v + m * v ^ 2 + 4 * B * v ^ 2 := by ring
    _ ≤ 1 + u + u ^ 2 + 4 * B * u ^ 2 := by rw [← hu]; gcongr
    _ = 1 + u + (1 + 4 * B) * u ^ 2 := by ring

/-- `‖1 + z‖² = 1 + 2 Re z + ‖z‖²`. -/
theorem norm_one_add_sq (z : ℂ) : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  ring

/-- **(R10) POW** (`proof/readout.md:66`; V3 M8): for every real `p ≥ 2` there is `C_p ≥ 0` such
that `|1+z|^p ≤ 1 + p Re z + C_p (|z|² + |z|^p)` for every complex `z`. -/
theorem one_add_rpow_le (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖1 + z‖ ^ p ≤ 1 + p * z.re + C * (‖z‖ ^ (2 : ℝ) + ‖z‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  set q := p / 2 with hq
  have hq1 : 1 ≤ q := by rw [hq]; linarith
  obtain ⟨K, hK, hexp⟩ := exp_le_quad (q * (5 / 4))
  set C₁ : ℝ := q + K * q ^ 2 * (25 / 4) with hC₁
  set C₂ : ℝ := (3 : ℝ) ^ p + 2 * p with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun z => ?_⟩
  set r := ‖z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg z
  have hrp : 0 ≤ r ^ p := Real.rpow_nonneg hr0 p
  have hr2 : r ^ (2 : ℝ) = r ^ 2 := by exact_mod_cast Real.rpow_natCast r 2
  rw [hr2]
  have hxr : -r ≤ z.re := by
    have := Complex.abs_re_le_norm z
    linarith [neg_abs_le z.re]
  have hxr' : z.re ≤ r := (Complex.re_le_norm z)
  by_cases hsmall : r ≤ 1 / 2
  · -- small `z`: `|1+z|^p = exp(q log(1 + y)) ≤ exp(q y)` with `y = 2 Re z + r²`
    set y := 2 * z.re + r ^ 2 with hy
    have hA : ‖1 + z‖ ^ 2 = 1 + y := by rw [norm_one_add_sq, hy]; ring
    have hpos : 0 < 1 + y := by
      have : 0 < 1 + y := by rw [hy]; nlinarith
      exact this
    have hnorm : ‖1 + z‖ ^ p = (1 + y) ^ q := by
      rw [← hA, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hq]
      congr 1
      push_cast
      ring
    have hlog : (1 + y) ^ q ≤ Real.exp (q * y) := by
      rw [Real.rpow_def_of_pos hpos, mul_comm (Real.log (1 + y))]
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hyabs : |y| ≤ 5 / 2 * r := by
      rw [abs_le]; constructor <;> nlinarith
    have huabs : |q * y| ≤ q * (5 / 4) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < q)]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith
    have he := hexp (q * y) huabs
    have hy2 : y ^ 2 ≤ 25 / 4 * r ^ 2 := by
      have := sq_abs y
      nlinarith [abs_nonneg y]
    rw [hnorm]
    calc (1 + y) ^ q ≤ Real.exp (q * y) := hlog
      _ ≤ 1 + q * y + K * (q * y) ^ 2 := he
      _ = 1 + p * z.re + q * r ^ 2 + K * q ^ 2 * y ^ 2 := by rw [hy, hq]; ring
      _ ≤ 1 + p * z.re + q * r ^ 2 + K * q ^ 2 * (25 / 4 * r ^ 2) := by gcongr
      _ = 1 + p * z.re + C₁ * r ^ 2 := by rw [hC₁]; ring
      _ ≤ 1 + p * z.re + (C₁ + C₂) * (r ^ 2 + r ^ p) := by nlinarith [sq_nonneg r]
  · -- large `z`: `|1+z| ≤ 3|z|`
    push Not at hsmall
    have h3 : ‖1 + z‖ ≤ 3 * r := by
      calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ = 1 + r := by simp [hr]
        _ ≤ 3 * r := by linarith
    have hpow : ‖1 + z‖ ^ p ≤ (3 : ℝ) ^ p * r ^ p := by
      rw [← Real.mul_rpow (by norm_num) hr0]
      exact Real.rpow_le_rpow (norm_nonneg _) h3 hp0.le
    have h3p : (0 : ℝ) ≤ (3 : ℝ) ^ p := by positivity
    have hpr : p * r ≤ 2 * p * r ^ 2 := by
      have := mul_nonneg (mul_nonneg hp0.le hr0) (by linarith : (0 : ℝ) ≤ 2 * r - 1)
      nlinarith
    calc ‖1 + z‖ ^ p ≤ (3 : ℝ) ^ p * r ^ p := hpow
      _ ≤ 1 + p * z.re + C₂ * (r ^ 2 + r ^ p) := by
          rw [hC₂]
          nlinarith [mul_nonneg h3p (sq_nonneg r), mul_nonneg hp0.le hrp]
      _ ≤ 1 + p * z.re + (C₁ + C₂) * (r ^ 2 + r ^ p) := by nlinarith [sq_nonneg r]

/-- **(R10) under a conditional expectation** (`proof/readout.md:64–68, 102`): for every real
`p ≥ 2` there is `C_p ≥ 0` such that on every finite probability space `(Ω, π)` and for every
complex variable `Z`, `E|1+Z|^p ≤ exp(p |E Z| + C_p E(|Z|² + |Z|^p))`.  (From `one_add_rpow_le`,
`Re E Z ≤ |E Z|` and `1 + x ≤ eˣ`.) -/
theorem expect_one_add_rpow_le (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [Fintype Ω] (π : Ω → ℝ), (∀ ω, 0 ≤ π ω) → ∑ ω, π ω = 1 →
      ∀ Z : Ω → ℂ,
        ∑ ω, π ω * ‖1 + Z ω‖ ^ p ≤
          Real.exp (p * ‖∑ ω, (π ω : ℂ) * Z ω‖ +
            C * ∑ ω, π ω * (‖Z ω‖ ^ (2 : ℝ) + ‖Z ω‖ ^ p)) := by
  obtain ⟨C, hC, h⟩ := one_add_rpow_le p hp
  refine ⟨C, hC, fun {Ω} _ π hπ0 hπ1 Z => ?_⟩
  have hre : ∑ ω, π ω * (Z ω).re ≤ ‖∑ ω, (π ω : ℂ) * Z ω‖ := by
    have e : (∑ ω, (π ω : ℂ) * Z ω).re = ∑ ω, π ω * (Z ω).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp
    rw [← e]
    exact Complex.re_le_norm _
  calc ∑ ω, π ω * ‖1 + Z ω‖ ^ p
      ≤ ∑ ω, π ω * (1 + p * (Z ω).re + C * (‖Z ω‖ ^ (2 : ℝ) + ‖Z ω‖ ^ p)) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h (Z ω)) (hπ0 ω)
    _ = 1 + p * ∑ ω, π ω * (Z ω).re + C * ∑ ω, π ω * (‖Z ω‖ ^ (2 : ℝ) + ‖Z ω‖ ^ p) := by
        have e : ∀ ω, π ω * (1 + p * (Z ω).re + C * (‖Z ω‖ ^ (2 : ℝ) + ‖Z ω‖ ^ p)) =
            π ω + p * (π ω * (Z ω).re) + C * (π ω * (‖Z ω‖ ^ (2 : ℝ) + ‖Z ω‖ ^ p)) :=
          fun ω => by ring
        simp_rw [e]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hπ1]
    _ ≤ 1 + (p * ‖∑ ω, (π ω : ℂ) * Z ω‖ + C * ∑ ω, π ω * (‖Z ω‖ ^ (2 : ℝ) + ‖Z ω‖ ^ p)) := by
        have : p * ∑ ω, π ω * (Z ω).re ≤ p * ‖∑ ω, (π ω : ℂ) * Z ω‖ :=
          mul_le_mul_of_nonneg_left hre (by linarith)
        linarith
    _ ≤ _ := by
        rw [add_comm]
        exact Real.add_one_le_exp _

end CritFPTAS.AH

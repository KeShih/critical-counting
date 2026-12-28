import CritFPTAS.Imports
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# CLOCK-DISCRETE, part 2: grid times, the ε → 0 step, and Riemann sums

Spin-core shared node CLOCK-DISCRETE (`reports/simplify/SPINCORE-SIMPLIFIED.md` §3.3; design log
`reports/SCCLOCK-design.md`). Graph-free real analysis.

* `gridT ε k = -k log(1-ε)` is the continuous time at which Bernoulli-`ε` thinning after `k` steps
  has the same survival probability as a rate-one clock: `(1-ε)^k = e^{-t_k}`
  (`one_sub_pow_eq_exp_gridT`). Source (`G1-clocks.md` §0 item 5 and its check §2): "the posterior
  family is identical, with `e^{-t}` replaced by `(1-ε)^k`"; "Bernoulli-ε thinning is exactly the
  continuous rate-one clock process sampled at the times `t_k = −k log(1−ε)`".
* `gridT_hit`: every time `τ ≥ 0` is hit exactly after `j` steps by `ε_j = 1 - e^{-τ/j} ≤ τ/j`.
* `le_of_forall_small_le_add` (LIM): "letting `ε → 0` is the elementary step
  `∀ε>0, X ≤ Y + C_nε ⇒ X ≤ Y`" (`G1-clocks.md` §6 item 6). The constant `C` is quantified
  before `ε`.
* `riemann_exp`, `riemann_rpow` (RIEMANN): "Time integrals become Riemann sums:
  `Σ_k ε e^{−ckεm} ≤ ε + 1/(cm)`, … `Σ_k ε(kε)^{−α} ≤ Cδ^{1−α}`" (`G1-clocks.md` §6 item 7), with the
  first-step cap of the check (§2 "Nit": evaluate at `(k+1)ε`).

Reuse: Mathlib `Real.exp_nat_mul`, `Real.log_le_sub_one_of_pos`, `Real.add_one_le_exp`,
`Real.one_sub_le_exp_neg`, `le_of_forall_pos_le_add`, `rpow_one_add_le_one_add_mul_self` (root namespace).
-/

namespace CritFPTAS.SCClock

open Finset

/-- The grid time `t_k = -k log(1-ε)` of the `k`-th thinning step. -/
noncomputable def gridT (ε : ℝ) (k : ℕ) : ℝ := -((k : ℝ) * Real.log (1 - ε))

/-- **GRID.** `(1-ε)^k = e^{-t_k}`: the discrete posterior activities `a(1-ε)^k` are the
continuous ones `a e^{-t}` at the grid times. -/
theorem one_sub_pow_eq_exp_gridT {ε : ℝ} (hε1 : ε < 1) (k : ℕ) :
    (1 - ε) ^ k = Real.exp (-(gridT ε k)) := by
  unfold gridT
  rw [neg_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]

/-- **GRID.** `kε ≤ t_k ≤ kε/(1-ε)`. -/
theorem gridT_bounds {ε : ℝ} (hε1 : ε < 1) (k : ℕ) :
    (k : ℝ) * ε ≤ gridT ε k ∧ gridT ε k ≤ (k : ℝ) * ε / (1 - ε) := by
  have h1 : 0 < 1 - ε := by linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlo : Real.log (1 - ε) ≤ -ε := by
    have := Real.log_le_sub_one_of_pos h1; linarith
  have hhi : -(ε / (1 - ε)) ≤ Real.log (1 - ε) := by
    have h2 : 0 < 1 / (1 - ε) := by positivity
    have := Real.log_le_sub_one_of_pos h2
    rw [one_div, Real.log_inv] at this
    have h3 : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by field_simp; ring
    linarith
  unfold gridT
  constructor
  · nlinarith
  · rw [mul_div_assoc]
    nlinarith

/-- **GRID.** The time `τ ≥ 0` is a grid time: after `j ≥ 1` steps of `ε_j = 1 - e^{-τ/j}`,
and `0 ≤ ε_j ≤ τ/j`, `ε_j < 1`. -/
theorem gridT_hit {τ : ℝ} (hτ : 0 ≤ τ) {j : ℕ} (hj : 0 < j) :
    gridT (1 - Real.exp (-(τ / j))) j = τ ∧ 0 ≤ 1 - Real.exp (-(τ / j)) ∧
      1 - Real.exp (-(τ / j)) ≤ τ / j ∧ 1 - Real.exp (-(τ / j)) < 1 := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gridT
    rw [sub_sub_cancel, Real.log_exp]
    field_simp
  · have : Real.exp (-(τ / j)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ τ / j := by positivity
      linarith
    linarith
  · have := Real.one_sub_le_exp_neg (τ / j); linarith
  · have := Real.exp_pos (-(τ / j)); linarith

/-- **LIM** (the `ε → 0` step). If `X ≤ Y + Cε` for every `ε ∈ (0, ε₀]`, with `C` fixed before `ε`,
then `X ≤ Y`. -/
theorem le_of_forall_small_le_add {X Y C ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → X ≤ Y + C * ε) : X ≤ Y := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := min ε₀ (δ / (|C| + 1)) with hεdef
  have hC1 : 0 < |C| + 1 := by positivity
  have hεpos : 0 < ε := lt_min hε₀ (div_pos hδ hC1)
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hεδ : ε ≤ δ / (|C| + 1) := min_le_right _ _
  have h1 := h ε hεpos hεle
  have h2 : C * ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self C) hεpos.le
  have h3 : |C| * ε ≤ δ := by
    calc |C| * ε ≤ (|C| + 1) * ε := by nlinarith [abs_nonneg C]
      _ ≤ (|C| + 1) * (δ / (|C| + 1)) := mul_le_mul_of_nonneg_left hεδ hC1.le
      _ = δ := by field_simp
  linarith

/-- **RIEMANN** (exponential form): `∑_{k<K} ε e^{-c t_k} ≤ ε + 1/c` for `c > 0`, `0 < ε < 1`. -/
theorem riemann_exp {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (K : ℕ) :
    ∑ k ∈ range K, ε * Real.exp (-(c * gridT ε k)) ≤ ε + 1 / c := by
  set r := Real.exp (-(c * ε)) with hr
  have hx : 0 < c * ε := mul_pos hc hε0
  have hr0 : 0 < r := Real.exp_pos _
  have hrinv : r * Real.exp (c * ε) = 1 := by rw [hr, ← Real.exp_add]; simp
  have hr1 : r * (1 + c * ε) ≤ 1 := by
    have h := Real.add_one_le_exp (c * ε)
    nlinarith
  have hrlt : r < 1 := by nlinarith
  have h1r : 0 < 1 - r := by linarith
  have hterm : ∀ k ∈ range K, ε * Real.exp (-(c * gridT ε k)) ≤ ε * r ^ k := by
    intro k _
    apply mul_le_mul_of_nonneg_left _ hε0.le
    rw [hr, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have := (gridT_bounds hε1 k).1
    nlinarith
  have hgeom : ∑ k ∈ range K, r ^ k ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hrlt.ne K]
    have e : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
      rw [← neg_sub, ← neg_sub 1 r, neg_div_neg_eq]
    rw [e]
    apply div_le_div_of_nonneg_right _ h1r.le
    have := pow_nonneg hr0.le K
    linarith
  calc ∑ k ∈ range K, ε * Real.exp (-(c * gridT ε k))
      ≤ ∑ k ∈ range K, ε * r ^ k := sum_le_sum hterm
    _ = ε * ∑ k ∈ range K, r ^ k := by rw [mul_sum]
    _ ≤ ε * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hε0.le
    _ ≤ ε + 1 / c := by
        rw [mul_one_div, div_le_iff₀ h1r]
        have e : (ε + 1 / c) * (1 - r) - ε = (1 - r * (1 + c * ε)) / c := by
          field_simp; ring
        have : 0 ≤ (1 - r * (1 + c * ε)) / c := div_nonneg (by linarith) hc.le
        linarith

/-- **RIEMANN** (power form, first step capped): for `0 ≤ α < 1` and `ε > 0`,
`∑_{k<K} ε ((k+1)ε)^{-α} ≤ (Kε)^{1-α}/(1-α)`. -/
theorem riemann_rpow {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε) (K : ℕ) :
    ∑ k ∈ range K, ε * (((k : ℝ) + 1) * ε) ^ (-α) ≤ ((K : ℝ) * ε) ^ (1 - α) / (1 - α) := by
  have hp : 0 < 1 - α := by linarith
  have key : ∀ k : ℕ, ε * (((k : ℝ) + 1) * ε) ^ (-α) ≤
      ((((k : ℝ) + 1) * ε) ^ (1 - α) - ((k : ℝ) * ε) ^ (1 - α)) / (1 - α) := by
    intro k
    set y := ((k : ℝ) + 1) * ε with hy
    set x := (k : ℝ) * ε with hx
    have hy0 : 0 < y := by positivity
    have hx0 : 0 ≤ x := by positivity
    have hyx : y - x = ε := by rw [hy, hx]; ring
    have hs : -1 ≤ x / y - 1 := by
      have : 0 ≤ x / y := div_nonneg hx0 hy0.le
      linarith
    have hb := rpow_one_add_le_one_add_mul_self hs hp.le (by linarith : 1 - α ≤ 1)
    rw [add_sub_cancel, Real.div_rpow hx0 hy0.le] at hb
    have hyp : 0 < y ^ (1 - α) := Real.rpow_pos_of_pos hy0 _
    have hsplit : y ^ (1 - α) = y * y ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add hy0, Real.rpow_one]
    rw [div_le_iff₀ hyp] at hb
    rw [le_div_iff₀ hp]
    have e : (1 + (1 - α) * (x / y - 1)) * y ^ (1 - α) =
        y ^ (1 - α) - (1 - α) * (y - x) * y ^ (-α) := by
      rw [hsplit]; field_simp; ring
    rw [e, hyx] at hb
    linarith
  calc ∑ k ∈ range K, ε * (((k : ℝ) + 1) * ε) ^ (-α)
      ≤ ∑ k ∈ range K, ((((k : ℝ) + 1) * ε) ^ (1 - α) - ((k : ℝ) * ε) ^ (1 - α)) / (1 - α) :=
        sum_le_sum fun k _ => key k
    _ = (((K : ℝ) * ε) ^ (1 - α) - (((0 : ℕ) : ℝ) * ε) ^ (1 - α)) / (1 - α) := by
        rw [← sum_div]
        congr 1
        have := sum_range_sub (fun k : ℕ => ((k : ℝ) * ε) ^ (1 - α)) K
        simp only [Nat.cast_succ] at this
        exact this
    _ = ((K : ℝ) * ε) ^ (1 - α) / (1 - α) := by
        simp [Real.zero_rpow hp.ne']

end CritFPTAS.SCClock

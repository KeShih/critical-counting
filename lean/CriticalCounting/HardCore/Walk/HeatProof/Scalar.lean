import CriticalCounting.HardCore.Walk.Spectral
import Mathlib.Tactic.IntervalCases

/-!
# The scalar block estimate for the heat bound (Appendix C.1, "Heat")

Paper, Appendix C.1:

> The two roots in a block solve `u² − λu/d + 1/d = 0`. Near `λ = ±Δ` the roots separate and the
> slow real root satisfies `|u|^{j−2}(1 − u²) ≤ C/j`; the one-dimensional endpoint blocks act as
> `±1`. Elsewhere both moduli are uniformly below one; the triangular block power contributes at
> most `C j ρ^{j−1}`.

On a block with adjacency eigenvalue `λ` the block matrix `M = [[0, −1/d], [1, λ/d]]` satisfies
`M² = (λ/d) M − (1/d) I`, so `M^n = a_n M − (a_{n−1}/d) I` with the scalar sequence

  `a_0 = 0`, `a_1 = 1`, `a_{n+2} = (λ/d) a_{n+1} − a_n/d`   (`aSeq d λ`),

i.e. `a_n = Σ_{i+j=n−1} u₁^i u₂^j` for the two roots `u₁, u₂`. The whole heat bound reduces to the
scalar estimate (`natCast_mul_abs_aSeq_sub_le`)

  `n · |a_n − a_{n−2}| ≤ 20`   for all `n ≥ 1`, `d ≥ 2`, `|λ| ≤ d + 1`   (`n − 2` truncated).

Proof (three regimes, all real-variable):

* complex roots, `λ² < 4d`: the "Chebyshev energies"
  `a_{n+1}² − (λ/d) a_{n+1} a_n + a_n²/d = d^{−n}` and the analogous one for the trace sequence
  `t_n = u₁^n + u₂^n` (`tSeq`) give `|a_{n+1}| ≤ (n+1) d^{−n/2}`, `|t_n| ≤ 2 d^{−n/2}`;
* real roots `u ≥ v ≥ 0` with `u ≤ 4/5` (λ ≥ 0): `a_{n+1} = v^n + u a_n` gives
  `0 ≤ a_{n+1} ≤ (n+1) u^n`, and `t_n = u^n + v^n ≥ 0`;
  in these two regimes `a_{k+2} − a_k = t_{k+1} − (1 − 1/d) a_k` is bounded by
  `2ρ^{k+1} + k ρ^{k−1}` with `ρ = 4/5`, and `(k+2)(2ρ^{k+1} + kρ^{k−1}) ≤ 20`;
* separated real roots, `u ≥ 4/5` (so `u − v ≥ 7/40`): `(u − v)(a_{k+2} − a_k) =
  v^k(1 − v²) − u^k(1 − u²)` and the slow-root estimate `|u|^k (1 − u²) ≤ 2/(k+1)`
  (`pow_mul_one_sub_sq_le`, Walk/Spectral.lean).

Negative `λ` reduces to positive `λ` by `a_n(−λ) = (−1)^{n+1} a_n(λ)`.

## Deviations

* The paper's "`|u|^{j−2}(1 − u²) ≤ C/j`" and "`C j ρ^{j−1}`" are combined here into the single
  explicit constant `20`; no attempt at optimality (numerically, on a grid of `λ` with `n ≤ 300`
  and `d ∈ {2, 3, 4, 5, 8, 16, 50}`, the supremum of `n |a_n − a_{n−2}|` is `3(1 + 1/d) ≤ 4.5`,
  attained at `λ = 0`, `n = 3`).
* Instead of the triangular block power we bound the coefficient `a_n − a_{n−2}` of the block
  difference `M^n − M^{n−2}` directly; the endpoint blocks `λ = ±(d+1)` are covered by the same
  formula (no separate one-dimensional treatment is needed).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Walk.HeatProof

open CriticalCounting.HardCore.Walk

/-- The block coefficient sequence `a_0 = 0`, `a_1 = 1`, `a_{n+2} = (λ/d) a_{n+1} − a_n/d`. -/
def aSeq (d : ℕ) (lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => lam / d * aSeq d lam (n + 1) - aSeq d lam n / d

/-- The trace sequence `t_0 = 2`, `t_1 = λ/d`, same recursion (`t_n = u₁^n + u₂^n`). -/
def tSeq (d : ℕ) (lam : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => lam / d
  | n + 2 => lam / d * tSeq d lam (n + 1) - tSeq d lam n / d

variable {d : ℕ} {lam : ℝ}

@[simp] lemma aSeq_zero : aSeq d lam 0 = 0 := rfl

@[simp] lemma aSeq_one : aSeq d lam 1 = 1 := rfl

lemma aSeq_add_two (n : ℕ) :
    aSeq d lam (n + 2) = lam / d * aSeq d lam (n + 1) - aSeq d lam n / d := rfl

@[simp] lemma tSeq_zero : tSeq d lam 0 = 2 := rfl

@[simp] lemma tSeq_one : tSeq d lam 1 = lam / d := rfl

lemma tSeq_add_two (n : ℕ) :
    tSeq d lam (n + 2) = lam / d * tSeq d lam (n + 1) - tSeq d lam n / d := rfl

/-- `a_{k+2} = t_{k+1} + a_k / d`. -/
lemma aSeq_add_two_eq (k : ℕ) :
    aSeq d lam (k + 2) = tSeq d lam (k + 1) + aSeq d lam k / d := by
  induction k using Nat.twoStepInduction with
  | zero => simp [aSeq_add_two]
  | one =>
    show lam / d * (lam / d * 1 - 0 / d) - 1 / d = (lam / d * (lam / d) - 2 / d) + 1 / d
    ring
  | more n ih1 ih2 =>
    have e1 : aSeq d lam (n + 2 + 2) = lam / d * aSeq d lam (n + 1 + 2) - aSeq d lam (n + 2) / d :=
      rfl
    have e2 : tSeq d lam (n + 2 + 1) = lam / d * tSeq d lam (n + 1 + 1) - tSeq d lam (n + 1) / d :=
      rfl
    have e3 : aSeq d lam (n + 2) = lam / d * aSeq d lam (n + 1) - aSeq d lam n / d := rfl
    linear_combination e1 + lam / d * ih2 - e2 - ih1 / d - e3 / d

/-- The block difference coefficient in trace form: `a_{k+2} − a_k = t_{k+1} − (1 − 1/d) a_k`. -/
lemma aSeq_add_two_sub (k : ℕ) :
    aSeq d lam (k + 2) - aSeq d lam k = tSeq d lam (k + 1) - (1 - 1 / d) * aSeq d lam k := by
  rw [aSeq_add_two_eq]; ring

/-! ### Symmetry `λ ↦ −λ` -/

lemma aSeq_neg (n : ℕ) : aSeq d (-lam) n = (-1) ^ (n + 1) * aSeq d lam n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [aSeq_add_two, aSeq_add_two, ih1, ih2]
    ring

/-! ### Chebyshev energies (complex roots) -/

lemma energy_aSeq (hd : d ≠ 0) (n : ℕ) :
    aSeq d lam (n + 1) ^ 2 - lam / d * aSeq d lam (n + 1) * aSeq d lam n + aSeq d lam n ^ 2 / d =
      ((d : ℝ)⁻¹) ^ n := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  induction n with
  | zero => simp
  | succ n ih =>
    have h : aSeq d lam (n + 1 + 1) ^ 2 - lam / d * aSeq d lam (n + 1 + 1) * aSeq d lam (n + 1) +
        aSeq d lam (n + 1) ^ 2 / d = (d : ℝ)⁻¹ * (aSeq d lam (n + 1) ^ 2 -
          lam / d * aSeq d lam (n + 1) * aSeq d lam n + aSeq d lam n ^ 2 / d) := by
      rw [aSeq_add_two]; field_simp; ring
    rw [h, ih, pow_succ]; ring

lemma energy_tSeq (hd : d ≠ 0) (n : ℕ) :
    tSeq d lam (n + 1) ^ 2 - lam / d * tSeq d lam (n + 1) * tSeq d lam n + tSeq d lam n ^ 2 / d =
      ((d : ℝ)⁻¹) ^ n * (4 / d - lam ^ 2 / d ^ 2) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  induction n with
  | zero => simp; field_simp; ring
  | succ n ih =>
    have h : tSeq d lam (n + 1 + 1) ^ 2 - lam / d * tSeq d lam (n + 1 + 1) * tSeq d lam (n + 1) +
        tSeq d lam (n + 1) ^ 2 / d = (d : ℝ)⁻¹ * (tSeq d lam (n + 1) ^ 2 -
          lam / d * tSeq d lam (n + 1) * tSeq d lam n + tSeq d lam n ^ 2 / d) := by
      rw [tSeq_add_two]; field_simp; ring
    rw [h, ih, pow_succ]; ring

/-- The modulus `d^{−1/2}` of the complex roots. -/
def rC (d : ℕ) : ℝ := (√(d : ℝ))⁻¹

lemma rC_pos (hd : 1 ≤ d) : 0 < rC d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold rC; positivity

lemma rC_sq (hd : 1 ≤ d) : rC d ^ 2 = (d : ℝ)⁻¹ := by
  have : (0 : ℝ) ≤ d := by positivity
  unfold rC; rw [inv_pow, sq_sqrt this]

lemma rC_le (hd : 2 ≤ d) : rC d ≤ 4 / 5 := by
  have h1 : rC d ^ 2 ≤ (4 / 5) ^ 2 := by
    rw [rC_sq (by omega)]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num; linarith
  exact (abs_le_of_sq_le_sq h1 (by norm_num)).trans' (le_abs_self _)

/-- Complex (or double) roots: `|a_{n+1}| ≤ (n + 1) d^{−n/2}`. -/
lemma abs_aSeq_le_of_sq_le (hd : 1 ≤ d) (hlam : lam ^ 2 ≤ 4 * d) (n : ℕ) :
    |aSeq d lam (n + 1)| ≤ (n + 1) * rC d ^ n := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr0 := rC_pos hd
  set r := rC d with hr
  have hr2 : r ^ 2 = (d : ℝ)⁻¹ := rC_sq hd
  set c := lam / (2 * d) with hc
  have hc2 : c ^ 2 ≤ r ^ 2 := by
    rw [hr2, hc, div_pow, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hcr : |c| ≤ r := abs_le_of_sq_le_sq hc2 hr0.le
  induction n with
  | zero => simp
  | succ n ih =>
    have hE := energy_aSeq (lam := lam) (by omega : d ≠ 0) (n + 1)
    have hnn : (0 : ℝ) ≤ (d : ℝ)⁻¹ - c ^ 2 := by rw [← hr2]; linarith
    have hrr : (r ^ (n + 1)) ^ 2 = ((d : ℝ)⁻¹) ^ (n + 1) := by
      rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, hr2]
    have hsq : (aSeq d lam (n + 2) - c * aSeq d lam (n + 1)) ^ 2 ≤ (r ^ (n + 1)) ^ 2 := by
      have : (aSeq d lam (n + 2) - c * aSeq d lam (n + 1)) ^ 2 +
          ((d : ℝ)⁻¹ - c ^ 2) * aSeq d lam (n + 1) ^ 2 = (r ^ (n + 1)) ^ 2 := by
        rw [hrr, ← hE, hc]
        field_simp
        ring
      nlinarith [mul_nonneg hnn (sq_nonneg (aSeq d lam (n + 1)))]
    have h1 := abs_le_of_sq_le_sq hsq (by positivity)
    have h2 : |aSeq d lam (n + 2)| ≤ |c| * |aSeq d lam (n + 1)| + r ^ (n + 1) := by
      calc |aSeq d lam (n + 2)| = |c * aSeq d lam (n + 1) +
            (aSeq d lam (n + 2) - c * aSeq d lam (n + 1))| := by ring_nf
        _ ≤ |c * aSeq d lam (n + 1)| + |aSeq d lam (n + 2) - c * aSeq d lam (n + 1)| :=
            abs_add_le _ _
        _ ≤ |c| * |aSeq d lam (n + 1)| + r ^ (n + 1) := by rw [abs_mul]; linarith
    have h3 : |c| * |aSeq d lam (n + 1)| ≤ r * (((n : ℝ) + 1) * r ^ n) :=
      mul_le_mul hcr ih (abs_nonneg _) hr0.le
    calc |aSeq d lam (n + 1 + 1)| = |aSeq d lam (n + 2)| := rfl
      _ ≤ r * (((n : ℝ) + 1) * r ^ n) + r ^ (n + 1) := by linarith
      _ = ((n + 1 : ℕ) + 1) * r ^ (n + 1) := by push_cast; ring

/-- Complex roots: `|t_n| ≤ 2 d^{−n/2}`. -/
lemma abs_tSeq_le_of_sq_lt (hd : 1 ≤ d) (hlam : lam ^ 2 < 4 * d) (n : ℕ) :
    |tSeq d lam n| ≤ 2 * rC d ^ n := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr0 := rC_pos hd
  set r := rC d with hr
  have hr2 : r ^ 2 = (d : ℝ)⁻¹ := rC_sq hd
  set c := lam / (2 * d) with hc
  have hpos : (0 : ℝ) < (d : ℝ)⁻¹ - c ^ 2 := by
    rw [hc, div_pow, sub_pos, div_lt_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hE := energy_tSeq (lam := lam) (by omega : d ≠ 0) n
  have hid : (tSeq d lam (n + 1) - c * tSeq d lam n) ^ 2 +
      ((d : ℝ)⁻¹ - c ^ 2) * tSeq d lam n ^ 2 =
      ((d : ℝ)⁻¹ - c ^ 2) * (2 * r ^ n) ^ 2 := by
    have : ((d : ℝ)⁻¹ - c ^ 2) * (2 * r ^ n) ^ 2 =
        ((d : ℝ)⁻¹) ^ n * (4 / d - lam ^ 2 / d ^ 2) := by
      have hrr : (r ^ n) ^ 2 = ((d : ℝ)⁻¹) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul, hr2]
      rw [mul_pow, hrr, hc]
      field_simp
      ring
    rw [this, ← hE, hc]
    field_simp
    ring
  have hle : ((d : ℝ)⁻¹ - c ^ 2) * tSeq d lam n ^ 2 ≤ ((d : ℝ)⁻¹ - c ^ 2) * (2 * r ^ n) ^ 2 := by
    nlinarith [sq_nonneg (tSeq d lam (n + 1) - c * tSeq d lam n)]
  have hsq : tSeq d lam n ^ 2 ≤ (2 * r ^ n) ^ 2 := le_of_mul_le_mul_left hle hpos
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-! ### Real roots -/

section RealRoots

variable (d lam)

/-- `w = √(λ² − 4d)`. -/
def wR : ℝ := √(lam ^ 2 - 4 * d)

/-- The larger real root `u = (λ + w)/(2d)`. -/
def uR : ℝ := (lam + wR d lam) / (2 * d)

/-- The smaller real root `v = (λ − w)/(2d)`. -/
def vR : ℝ := (lam - wR d lam) / (2 * d)

variable {d lam}

lemma wR_nonneg : 0 ≤ wR d lam := sqrt_nonneg _

variable (hd : 1 ≤ d) (h0 : 0 ≤ lam) (hreal : 4 * d ≤ lam ^ 2) (hlam : lam ≤ d + 1)
include hd h0 hreal

lemma wR_sq : wR d lam ^ 2 = lam ^ 2 - 4 * d := sq_sqrt (by linarith)

lemma wR_le : wR d lam ≤ lam := by
  unfold wR
  calc √(lam ^ 2 - 4 * d) ≤ √(lam ^ 2) := sqrt_le_sqrt (by
        have : (0 : ℝ) ≤ d := by positivity
        linarith)
    _ = lam := sqrt_sq h0

lemma uR_add_vR : uR d lam + vR d lam = lam / d := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold uR vR; field_simp; ring

lemma uR_mul_vR : uR d lam * vR d lam = 1 / d := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hw := wR_sq hd h0 hreal
  unfold uR vR
  field_simp
  nlinarith [hw]

lemma vR_nonneg : 0 ≤ vR d lam := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold vR
  have := wR_le hd h0 hreal
  apply div_nonneg <;> linarith

lemma vR_le_uR : vR d lam ≤ uR d lam := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have := wR_nonneg (d := d) (lam := lam)
  unfold uR vR
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

include hlam in
lemma uR_le_one : uR d lam ≤ 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs := uR_add_vR hd h0 hreal
  have hp := uR_mul_vR hd h0 hreal
  have hroot : uR d lam ^ 2 - lam * uR d lam / d + 1 / d = 0 := by
    have : lam * uR d lam / d = (uR d lam + vR d lam) * uR d lam := by rw [hs]; ring
    rw [this, ← hp]; ring
  have habs : |lam| ≤ d + 1 := by rw [abs_of_nonneg h0]; exact hlam
  exact (le_abs_self _).trans (abs_le_one_of_root hd habs hroot)

/-- `a_{n+1} = u^n + v a_n`. -/
lemma aSeq_succ_eq_u (n : ℕ) :
    aSeq d lam (n + 1) = uR d lam ^ n + vR d lam * aSeq d lam n := by
  have hs := uR_add_vR hd h0 hreal
  have hp := uR_mul_vR hd h0 hreal
  induction n with
  | zero => simp
  | succ n ih =>
    rw [aSeq_add_two, ← hs, div_eq_mul_one_div (aSeq d lam n), ← hp]
    rw [pow_succ]
    linear_combination uR d lam * ih

/-- `a_{n+1} = v^n + u a_n`. -/
lemma aSeq_succ_eq_v (n : ℕ) :
    aSeq d lam (n + 1) = vR d lam ^ n + uR d lam * aSeq d lam n := by
  have hs := uR_add_vR hd h0 hreal
  have hp := uR_mul_vR hd h0 hreal
  induction n with
  | zero => simp
  | succ n ih =>
    rw [aSeq_add_two, ← hs, div_eq_mul_one_div (aSeq d lam n), ← hp]
    rw [pow_succ]
    linear_combination vR d lam * ih

/-- `t_n = u^n + v^n`. -/
lemma tSeq_eq (n : ℕ) : tSeq d lam n = uR d lam ^ n + vR d lam ^ n := by
  have hs := uR_add_vR hd h0 hreal
  have hp := uR_mul_vR hd h0 hreal
  induction n using Nat.twoStepInduction with
  | zero => simp; norm_num
  | one => simp [hs]
  | more n ih1 ih2 =>
    rw [tSeq_add_two, ih1, ih2, ← hs, div_eq_mul_one_div _ (d : ℝ), ← hp]
    ring

lemma aSeq_nonneg (n : ℕ) : 0 ≤ aSeq d lam n := by
  have hv := vR_nonneg hd h0 hreal
  have hu : 0 ≤ uR d lam := hv.trans (vR_le_uR hd h0 hreal)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [aSeq_succ_eq_u hd h0 hreal]
    exact add_nonneg (pow_nonneg hu n) (mul_nonneg hv ih)

lemma aSeq_succ_le (n : ℕ) : aSeq d lam (n + 1) ≤ (n + 1) * uR d lam ^ n := by
  have hv := vR_nonneg hd h0 hreal
  have hvu := vR_le_uR hd h0 hreal
  have hu : 0 ≤ uR d lam := hv.trans hvu
  induction n with
  | zero => simp
  | succ n ih =>
    rw [aSeq_succ_eq_v hd h0 hreal]
    have h1 : vR d lam ^ (n + 1) ≤ uR d lam ^ (n + 1) := pow_le_pow_left₀ hv hvu _
    have h2 : uR d lam * aSeq d lam (n + 1) ≤ uR d lam * ((n + 1) * uR d lam ^ n) :=
      mul_le_mul_of_nonneg_left ih hu
    calc vR d lam ^ (n + 1) + uR d lam * aSeq d lam (n + 1)
        ≤ uR d lam ^ (n + 1) + uR d lam * ((n + 1) * uR d lam ^ n) := add_le_add h1 h2
      _ = ((n + 1 : ℕ) + 1) * uR d lam ^ (n + 1) := by push_cast; ring

/-- `(u − v) a_n = u^n − v^n`. -/
lemma sub_mul_aSeq (n : ℕ) :
    (uR d lam - vR d lam) * aSeq d lam n = uR d lam ^ n - vR d lam ^ n := by
  have h1 := aSeq_succ_eq_u hd h0 hreal n
  have h2 := aSeq_succ_eq_v hd h0 hreal n
  linear_combination h1 - h2

end RealRoots

/-! ### The numerical supremum -/

/-- `(j + 3)(2ρ^{j+2} + (j+1)ρ^j) ≤ 20` for `ρ = 4/5`. -/
lemma numeric_bound (j : ℕ) :
    ((j : ℝ) + 3) * (2 * (4 / 5 : ℝ) ^ (j + 2) + ((j : ℝ) + 1) * (4 / 5) ^ j) ≤ 20 := by
  set g : ℕ → ℝ := fun j => ((j : ℝ) + 3) * (2 * (4 / 5 : ℝ) ^ (j + 2) + ((j : ℝ) + 1) * (4 / 5) ^ j)
    with hg
  have hform : ∀ j, g j = (4 / 5 : ℝ) ^ j * (((j : ℝ) + 3) * ((j : ℝ) + 1 + 32 / 25)) := by
    intro j; simp only [hg, pow_add]; ring
  have hstep : ∀ j, 6 ≤ j → g (j + 1) ≤ g j := by
    intro j hj
    rw [hform, hform, pow_succ]
    have hj' : (6 : ℝ) ≤ j := by exact_mod_cast hj
    have hp : (0 : ℝ) ≤ (4 / 5) ^ j := by positivity
    push_cast
    have : (4 / 5 : ℝ) * (((j : ℝ) + 1 + 3) * ((j : ℝ) + 1 + 1 + 32 / 25)) ≤
        ((j : ℝ) + 3) * ((j : ℝ) + 1 + 32 / 25) := by nlinarith
    calc (4 / 5 : ℝ) ^ j * (4 / 5) * (((j : ℝ) + 1 + 3) * ((j : ℝ) + 1 + 1 + 32 / 25))
        = (4 / 5 : ℝ) ^ j * ((4 / 5) * (((j : ℝ) + 1 + 3) * ((j : ℝ) + 1 + 1 + 32 / 25))) := by
          ring
      _ ≤ (4 / 5 : ℝ) ^ j * (((j : ℝ) + 3) * ((j : ℝ) + 1 + 32 / 25)) :=
          mul_le_mul_of_nonneg_left this hp
  have htail : ∀ i, g (i + 6) ≤ g 6 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := hstep (i + 6) (by omega)
      rw [show i + 1 + 6 = i + 6 + 1 by ring]
      linarith
  have h6 : g 6 ≤ 20 := by rw [hform]; norm_num
  show g j ≤ 20
  rcases lt_or_ge j 6 with h | h
  · interval_cases j <;> norm_num [hg]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 6 := ⟨j - 6, by omega⟩
    exact (htail i).trans h6

/-! ### The scalar estimate -/

/-- For `0 ≤ λ ≤ d + 1`, `d ≥ 2`: `(j + 3) |a_{j+3} − a_{j+1}| ≤ 20`. -/
lemma main_nonneg (hd : 2 ≤ d) (h0 : 0 ≤ lam) (hlam : lam ≤ d + 1) (j : ℕ) :
    ((j : ℝ) + 3) * |aSeq d lam (j + 3) - aSeq d lam (j + 1)| ≤ 20 := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hj3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
  set ρ : ℝ := 4 / 5 with hρ
  -- the "small roots" bound
  have hsmall : ∀ T A : ℝ, |T| ≤ 2 * ρ ^ (j + 2) → |A| ≤ ((j : ℝ) + 1) * ρ ^ j →
      aSeq d lam (j + 3) - aSeq d lam (j + 1) = T - (1 - 1 / d) * A →
      ((j : ℝ) + 3) * |aSeq d lam (j + 3) - aSeq d lam (j + 1)| ≤ 20 := by
    intro T A hT hA heq
    have h1d : 0 ≤ 1 - 1 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one hd0]; linarith
    have h1d' : 1 - 1 / (d : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (d : ℝ) := by positivity
      linarith
    have hDle : |aSeq d lam (j + 3) - aSeq d lam (j + 1)| ≤
        2 * ρ ^ (j + 2) + ((j : ℝ) + 1) * ρ ^ j := by
      rw [heq]
      calc |T - (1 - 1 / d) * A| ≤ |T| + |(1 - 1 / d) * A| := abs_sub _ _
        _ = |T| + (1 - 1 / d) * |A| := by rw [abs_mul, abs_of_nonneg h1d]
        _ ≤ 2 * ρ ^ (j + 2) + 1 * (((j : ℝ) + 1) * ρ ^ j) :=
            add_le_add hT (mul_le_mul h1d' hA (abs_nonneg _) zero_le_one)
        _ = 2 * ρ ^ (j + 2) + ((j : ℝ) + 1) * ρ ^ j := by ring
    calc ((j : ℝ) + 3) * |aSeq d lam (j + 3) - aSeq d lam (j + 1)|
        ≤ ((j : ℝ) + 3) * (2 * ρ ^ (j + 2) + ((j : ℝ) + 1) * ρ ^ j) :=
          mul_le_mul_of_nonneg_left hDle hj3.le
      _ ≤ 20 := numeric_bound j
  have hD : aSeq d lam (j + 3) - aSeq d lam (j + 1) =
      tSeq d lam (j + 2) - (1 - 1 / d) * aSeq d lam (j + 1) := aSeq_add_two_sub (j + 1)
  rcases lt_or_ge (lam ^ 2) (4 * d) with hc | hr
  · -- complex roots
    have hr0 := rC_pos hd1
    have hrρ := rC_le hd
    refine hsmall _ _ ?_ ?_ hD
    · calc |tSeq d lam (j + 2)| ≤ 2 * rC d ^ (j + 2) := abs_tSeq_le_of_sq_lt hd1 hc _
        _ ≤ 2 * ρ ^ (j + 2) := by gcongr
    · calc |aSeq d lam (j + 1)| ≤ ((j : ℝ) + 1) * rC d ^ j := abs_aSeq_le_of_sq_le hd1 hc.le j
        _ ≤ ((j : ℝ) + 1) * ρ ^ j := by gcongr
  · -- real roots
    have hv := vR_nonneg hd1 h0 hr
    have hvu := vR_le_uR hd1 h0 hr
    have hu1 := uR_le_one hd1 h0 hr hlam
    have hu0 : 0 ≤ uR d lam := hv.trans hvu
    rcases le_or_gt (uR d lam) ρ with hsm | hbig
    · -- both roots `≤ 4/5`
      refine hsmall _ _ ?_ ?_ hD
      · rw [tSeq_eq hd1 h0 hr, abs_of_nonneg (by positivity)]
        have h1 : vR d lam ^ (j + 2) ≤ ρ ^ (j + 2) := pow_le_pow_left₀ hv (hvu.trans hsm) _
        have h2 : uR d lam ^ (j + 2) ≤ ρ ^ (j + 2) := pow_le_pow_left₀ hu0 hsm _
        linarith
      · rw [abs_of_nonneg (aSeq_nonneg hd1 h0 hr _)]
        calc aSeq d lam (j + 1) ≤ ((j : ℝ) + 1) * uR d lam ^ j := aSeq_succ_le hd1 h0 hr j
          _ ≤ ((j : ℝ) + 1) * ρ ^ j := by gcongr
    · -- separated roots: `u − v ≥ 7/40`
      have hp := uR_mul_vR hd1 h0 hr
      have hv58 : vR d lam ≤ 5 / 8 := by
        have : uR d lam * vR d lam ≤ 1 / 2 := by
          rw [hp, div_le_div_iff₀ hd0 (by norm_num)]; linarith
        rw [hρ] at hbig
        nlinarith
      have hsep : (7 : ℝ) / 40 ≤ uR d lam - vR d lam := by rw [hρ] at hbig; linarith
      have hid : (uR d lam - vR d lam) * (aSeq d lam (j + 3) - aSeq d lam (j + 1)) =
          vR d lam ^ (j + 1) * (1 - vR d lam ^ 2) - uR d lam ^ (j + 1) * (1 - uR d lam ^ 2) := by
        rw [mul_sub, sub_mul_aSeq hd1 h0 hr, sub_mul_aSeq hd1 h0 hr]; ring
      have hFu := pow_mul_one_sub_sq_le (u := uR d lam) (by rw [abs_of_nonneg hu0]; exact hu1)
        (j + 1)
      have hFv := pow_mul_one_sub_sq_le (u := vR d lam)
        (by rw [abs_of_nonneg hv]; exact hvu.trans hu1) (j + 1)
      rw [abs_of_nonneg hu0] at hFu
      rw [abs_of_nonneg hv] at hFv
      have hFu0 : 0 ≤ uR d lam ^ (j + 1) * (1 - uR d lam ^ 2) :=
        mul_nonneg (pow_nonneg hu0 _) (by nlinarith)
      have hFv0 : 0 ≤ vR d lam ^ (j + 1) * (1 - vR d lam ^ 2) :=
        mul_nonneg (pow_nonneg hv _) (by nlinarith)
      have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      push_cast at hFu hFv
      rw [show ((j : ℝ) + 1 + 1) = (j : ℝ) + 2 by ring] at hFu hFv
      have habs : (uR d lam - vR d lam) * |aSeq d lam (j + 3) - aSeq d lam (j + 1)| ≤
          2 / ((j : ℝ) + 2) := by
        rw [← abs_of_pos (by linarith : (0 : ℝ) < uR d lam - vR d lam), ← abs_mul, hid,
          abs_le]
        constructor <;> linarith
      have hD0 := abs_nonneg (aSeq d lam (j + 3) - aSeq d lam (j + 1))
      have h7 : (7 : ℝ) / 40 * |aSeq d lam (j + 3) - aSeq d lam (j + 1)| ≤ 2 / ((j : ℝ) + 2) :=
        (mul_le_mul_of_nonneg_right hsep hD0).trans habs
      rw [le_div_iff₀ hj2] at h7
      have h2 : |aSeq d lam (j + 3) - aSeq d lam (j + 1)| * 2 ≤
          |aSeq d lam (j + 3) - aSeq d lam (j + 1)| * ((j : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith) hD0
      have he : ((j : ℝ) + 3) * |aSeq d lam (j + 3) - aSeq d lam (j + 1)| =
          |aSeq d lam (j + 3) - aSeq d lam (j + 1)| * ((j : ℝ) + 2) +
            |aSeq d lam (j + 3) - aSeq d lam (j + 1)| := by ring
      have h8 : 7 / 40 * |aSeq d lam (j + 3) - aSeq d lam (j + 1)| * ((j : ℝ) + 2) =
          7 / 40 * (|aSeq d lam (j + 3) - aSeq d lam (j + 1)| * ((j : ℝ) + 2)) := by ring
      linarith

/-- **The scalar block estimate.** For `d ≥ 2`, `|λ| ≤ d + 1` and `n ≥ 1`:
`n · |a_n − a_{n−2}| ≤ 20` (`n − 2` truncated at `0`, `a_0 = 0`). -/
theorem natCast_mul_abs_aSeq_sub_le (hd : 2 ≤ d) (hlam : |lam| ≤ d + 1) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * |aSeq d lam n - aSeq d lam (n - 2)| ≤ 20 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  match n, hn with
  | 1, _ => norm_num
  | 2, _ =>
    have h : aSeq d lam 2 - aSeq d lam (2 - 2) = lam / d := by
      show lam / d * 1 - 0 / d - 0 = lam / d
      ring
    rw [h, abs_div, abs_of_pos hd0, Nat.cast_ofNat, mul_div_assoc', div_le_iff₀ hd0]
    linarith
  | j + 3, _ =>
    rw [show j + 3 - 2 = j + 1 by omega]
    push_cast
    rcases le_total 0 lam with h0 | h0
    · exact main_nonneg hd h0 ((le_abs_self lam).trans hlam) j
    · have := main_nonneg (lam := -lam) hd (by linarith) (by rw [abs_le] at hlam; linarith) j
      rw [aSeq_neg, aSeq_neg] at this
      rw [show (-1 : ℝ) ^ (j + 3 + 1) * aSeq d lam (j + 3) - (-1) ^ (j + 1 + 1) * aSeq d lam (j + 1)
          = (-1) ^ j * (aSeq d lam (j + 3) - aSeq d lam (j + 1)) by ring, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul] at this
      exact this

/-- The scalar estimate in the form `|a_n − a_{n−2}| ≤ 20/n`. -/
theorem abs_aSeq_sub_le (hd : 2 ≤ d) (hlam : |lam| ≤ d + 1) {n : ℕ} (hn : 1 ≤ n) :
    |aSeq d lam n - aSeq d lam (n - 2)| ≤ 20 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn0, mul_comm]
  exact natCast_mul_abs_aSeq_sub_le hd hlam hn

/-! ### The inhomogeneous block recursion: convolution formula -/

/-- If `ξ_0 = 0`, `ξ_1 = e_0` and `ξ_{m+2} = (λ/d) ξ_{m+1} − ξ_m/d + e_{m+1}`, then
`ξ_m = Σ_{j<m} a_{m−j} e_j`. -/
theorem conv_formula (ξ e : ℕ → ℝ) (h0 : ξ 0 = 0) (h1 : ξ 1 = e 0)
    (hrec : ∀ m, ξ (m + 2) = lam / d * ξ (m + 1) - ξ m / d + e (m + 1)) (m : ℕ) :
    ξ m = ∑ j ∈ range m, aSeq d lam (m - j) * e j := by
  induction m using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1]
  | more m ih1 ih2 =>
    rw [hrec, ih1, ih2, sum_range_succ _ (m + 1), sum_range_succ _ m, sum_range_succ _ m]
    have hsum : ∑ j ∈ range m, aSeq d lam (m + 2 - j) * e j =
        lam / d * ∑ j ∈ range m, aSeq d lam (m + 1 - j) * e j -
          (∑ j ∈ range m, aSeq d lam (m - j) * e j) / d := by
      rw [mul_sum, div_eq_mul_inv (∑ j ∈ range m, aSeq d lam (m - j) * e j), sum_mul,
        ← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      rw [show m + 2 - j = (m - j) + 2 by omega, show m + 1 - j = (m - j) + 1 by omega,
        aSeq_add_two]
      ring
    rw [hsum, show m + 2 - m = 2 by omega, show m + 2 - (m + 1) = 1 by omega,
      show m + 1 - m = 1 by omega]
    have ha2 : aSeq d lam 2 = lam / d := by simp [aSeq_add_two]
    rw [ha2, aSeq_one]
    ring

/-- The difference form: `ξ_m − ξ_{m−2} = Σ_{j<m} (a_{m−j} − a_{m−2−j}) e_j`. -/
theorem conv_sub (ξ e : ℕ → ℝ) (h0 : ξ 0 = 0) (h1 : ξ 1 = e 0)
    (hrec : ∀ m, ξ (m + 2) = lam / d * ξ (m + 1) - ξ m / d + e (m + 1)) (m : ℕ) :
    ξ m - ξ (m - 2) = ∑ j ∈ range m, (aSeq d lam (m - j) - aSeq d lam (m - j - 2)) * e j := by
  rw [conv_formula ξ e h0 h1 hrec m, conv_formula ξ e h0 h1 hrec (m - 2)]
  have : ∑ j ∈ range (m - 2), aSeq d lam (m - 2 - j) * e j =
      ∑ j ∈ range m, aSeq d lam (m - j - 2) * e j := by
    rw [← sum_subset (range_subset_range.2 (by omega : m - 2 ≤ m))
      (f := fun j => aSeq d lam (m - j - 2) * e j) ?_]
    · exact sum_congr rfl fun j _ => by rw [show m - 2 - j = m - j - 2 by omega]
    · intro j hj hj'
      rw [mem_range] at hj hj'
      simp only [show m - j - 2 = 0 by omega, aSeq_zero, zero_mul]
  rw [this, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

end CriticalCounting.HardCore.Walk.HeatProof

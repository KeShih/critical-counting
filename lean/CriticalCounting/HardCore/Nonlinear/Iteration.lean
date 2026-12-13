import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Iterating the slot estimates over the `d` slots

Paper, §2: "Write `v_i = v_{R_i}`, with `v_{d+1} = 1` on the piece. Since `(z_i − y_i) R_i = R_{i+1}`,
the product estimate and clipping imply `‖(z_i − C(q_i)) v_i − v_{i+1}‖_{1,ν_t} ≤ C √δ`. Here the
clipping error multiplies `v_i` of bounded empirical `L²` norm. The factors `z_i − C(q_i)` have
uniformly bounded inverses. Iterating over the fixed `d` slots gives
`‖v_1 − R_1(z, C(q))‖_{1,ν_t} ≤ C √δ`."

On a finite record set `Ω` with weights `ν ≥ 0` and the weighted `ℓ¹` seminorm
`l1 ν f = Σ_ω ν(ω) ‖f(ω)‖` of complex functions:

* `l1_sub_prod_inv_le` (target (c)): if `v_d = 1`, `a_i(ω) ≠ 0`, `‖a_i(ω)^{-1}‖ ≤ M` and
  `‖a_i v_i − v_{i+1}‖_{1,ν} ≤ ε_i` for `i < d`, then
  `‖v_0 − ∏_{i<d} a_i^{-1}‖_{1,ν} ≤ Σ_{i<d} M^{i+1} ε_i` (backward induction; slots are indexed
  `0, …, d − 1` instead of the paper's `1, …, d`).
* `l1_slot_clip_le`: the clipping step — replacing the pulled value `q` by `C(q)` in the factor
  `z − q` costs at most `‖q − C(q)‖_{2,ν} · ‖v‖_{2,ν}` (Cauchy–Schwarz).

## Deviations

* Explicit constant `Σ_{i<d} M^{i+1} ε_i` in place of `C √δ`.
* `l1_slot_clip_le` is stated for arbitrary real `q`, `C(q)`; the bounds on `‖q − C(q)‖_{2,ν}`
  and `‖v‖_{2,ν}` are inputs.
-/

noncomputable section

namespace CriticalCounting.Nonlinear

open Finset

variable {Ω : Type*} [Fintype Ω]

/-- Weighted `ℓ¹` seminorm of a complex function on finitely many records. -/
def l1 (ν : Ω → ℝ) (f : Ω → ℂ) : ℝ := ∑ ω, ν ω * ‖f ω‖

/-- Weighted `ℓ²` seminorm of a complex function on finitely many records. -/
def l2 (ν : Ω → ℝ) (f : Ω → ℂ) : ℝ := Real.sqrt (∑ ω, ν ω * ‖f ω‖ ^ 2)

lemma l1_nonneg {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (f : Ω → ℂ) : 0 ≤ l1 ν f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hν ω) (norm_nonneg _)

/-- One backward step: `‖v_k − P_k‖ ≤ M ‖a_k v_k − v_{k+1}‖ + M ‖v_{k+1} − P_{k+1}‖`
pointwise, where `P_k = a_k^{-1} P_{k+1}`. -/
lemma norm_step_le {a vk vk1 P1 : ℂ} {M : ℝ} (ha : a ≠ 0) (hM : ‖a⁻¹‖ ≤ M) :
    ‖vk - a⁻¹ * P1‖ ≤ M * ‖a * vk - vk1‖ + M * ‖vk1 - P1‖ := by
  have e : vk - a⁻¹ * P1 = a⁻¹ * (a * vk - vk1) + a⁻¹ * (vk1 - P1) := by
    field_simp
    ring
  rw [e]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))

/-- The backward bound for all suffixes: for `k ≤ d`,
`‖v_k − ∏_{k ≤ i < d} a_i^{-1}‖_{1,ν} ≤ Σ_{k ≤ i < d} M^{i+1−k} ε_i`. -/
lemma l1_sub_prod_inv_le_aux {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) {d : ℕ} (a v : ℕ → Ω → ℂ)
    (ε : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ ω, v d ω = 1)
    (ha : ∀ i < d, ∀ ω, a i ω ≠ 0 ∧ ‖(a i ω)⁻¹‖ ≤ M)
    (hε : ∀ i < d, l1 ν (fun ω => a i ω * v i ω - v (i + 1) ω) ≤ ε i) :
    ∀ n k, k + n = d →
      l1 ν (fun ω => v k ω - ∏ i ∈ Ico k d, (a i ω)⁻¹) ≤ ∑ i ∈ Ico k d, M ^ (i + 1 - k) * ε i := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp only [add_zero] at hk
    subst hk
    simp [l1, hv]
  | succ n ih =>
    intro k hk
    have hkd : k < d := by omega
    have h1 := ih (k + 1) (by omega)
    rw [Finset.sum_eq_sum_Ico_succ_bot hkd]
    have hprod : ∀ ω, ∏ i ∈ Ico k d, (a i ω)⁻¹ = (a k ω)⁻¹ * ∏ i ∈ Ico (k + 1) d, (a i ω)⁻¹ :=
      fun ω => Finset.prod_eq_prod_Ico_succ_bot hkd _
    have hsum : ∑ i ∈ Ico (k + 1) d, M ^ (i + 1 - k) * ε i
        = M * ∑ i ∈ Ico (k + 1) d, M ^ (i + 1 - (k + 1)) * ε i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [show i + 1 - k = (i + 1 - (k + 1)) + 1 by omega, pow_succ]
      ring
    rw [hsum, show k + 1 - k = 1 by omega, pow_one]
    -- pointwise step, then sum
    have hpt : ∀ ω, ν ω * ‖v k ω - ∏ i ∈ Ico k d, (a i ω)⁻¹‖
        ≤ M * (ν ω * ‖a k ω * v k ω - v (k + 1) ω‖)
          + M * (ν ω * ‖v (k + 1) ω - ∏ i ∈ Ico (k + 1) d, (a i ω)⁻¹‖) := fun ω => by
      rw [hprod ω]
      have := norm_step_le (vk := v k ω) (vk1 := v (k + 1) ω)
        (P1 := ∏ i ∈ Ico (k + 1) d, (a i ω)⁻¹) (ha k hkd ω).1 (ha k hkd ω).2
      have h := mul_le_mul_of_nonneg_left this (hν ω)
      linarith
    calc l1 ν (fun ω => v k ω - ∏ i ∈ Ico k d, (a i ω)⁻¹)
        ≤ ∑ ω, (M * (ν ω * ‖a k ω * v k ω - v (k + 1) ω‖)
          + M * (ν ω * ‖v (k + 1) ω - ∏ i ∈ Ico (k + 1) d, (a i ω)⁻¹‖)) :=
          Finset.sum_le_sum fun ω _ => hpt ω
      _ = M * l1 ν (fun ω => a k ω * v k ω - v (k + 1) ω)
          + M * l1 ν (fun ω => v (k + 1) ω - ∏ i ∈ Ico (k + 1) d, (a i ω)⁻¹) := by
          rw [Finset.sum_add_distrib, l1, l1, Finset.mul_sum, Finset.mul_sum]
      _ ≤ M * ε k + M * ∑ i ∈ Ico (k + 1) d, M ^ (i + 1 - (k + 1)) * ε i :=
          add_le_add (mul_le_mul_of_nonneg_left (hε k hkd) hM)
            (mul_le_mul_of_nonneg_left h1 hM)

/-- **Iteration over the `d` slots** (target (c)): if `v_d = 1`, the factors `a_i` are invertible
with `‖a_i^{-1}‖ ≤ M`, and `‖a_i v_i − v_{i+1}‖_{1,ν} ≤ ε_i` for `i < d`, then
`‖v_0 − ∏_{i<d} a_i^{-1}‖_{1,ν} ≤ Σ_{i<d} M^{i+1} ε_i`. -/
theorem l1_sub_prod_inv_le {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) {d : ℕ} (a v : ℕ → Ω → ℂ)
    (ε : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ ω, v d ω = 1)
    (ha : ∀ i < d, ∀ ω, a i ω ≠ 0 ∧ ‖(a i ω)⁻¹‖ ≤ M)
    (hε : ∀ i < d, l1 ν (fun ω => a i ω * v i ω - v (i + 1) ω) ≤ ε i) :
    l1 ν (fun ω => v 0 ω - ∏ i ∈ range d, (a i ω)⁻¹) ≤ ∑ i ∈ range d, M ^ (i + 1) * ε i := by
  have h := l1_sub_prod_inv_le_aux hν a v ε hM hv ha hε d 0 (by omega)
  simp only [Nat.sub_zero] at h
  rw [Finset.range_eq_Ico]
  exact h

/-- Uniform version: with `ε_i ≤ ε`, `‖v_0 − ∏_{i<d} a_i^{-1}‖_{1,ν} ≤ (Σ_{i<d} M^{i+1}) ε`. -/
theorem l1_sub_prod_inv_le_uniform {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) {d : ℕ} (a v : ℕ → Ω → ℂ)
    {ε M : ℝ} (hM : 0 ≤ M) (hv : ∀ ω, v d ω = 1)
    (ha : ∀ i < d, ∀ ω, a i ω ≠ 0 ∧ ‖(a i ω)⁻¹‖ ≤ M)
    (hε : ∀ i < d, l1 ν (fun ω => a i ω * v i ω - v (i + 1) ω) ≤ ε) :
    l1 ν (fun ω => v 0 ω - ∏ i ∈ range d, (a i ω)⁻¹) ≤ (∑ i ∈ range d, M ^ (i + 1)) * ε := by
  have h := l1_sub_prod_inv_le hν a v (fun _ => ε) hM hv ha hε
  rw [Finset.sum_mul]
  exact h

/-- **The clipping step**: `‖(z − C) v − v'‖_{1,ν} ≤ ‖(z − q) v − v'‖_{1,ν} + ‖q − C‖_{2,ν} ‖v‖_{2,ν}`
for real functions `q`, `C` (Cauchy–Schwarz). -/
theorem l1_slot_clip_le {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (ζ : ℂ) (q C : Ω → ℝ) (v v' : Ω → ℂ) :
    l1 ν (fun ω => (ζ - C ω) * v ω - v' ω)
      ≤ l1 ν (fun ω => (ζ - q ω) * v ω - v' ω)
        + l2 ν (fun ω => ((q ω - C ω : ℝ) : ℂ)) * l2 ν v := by
  have hpt : ∀ ω, ν ω * ‖(ζ - C ω) * v ω - v' ω‖
      ≤ ν ω * ‖(ζ - q ω) * v ω - v' ω‖ + ν ω * (‖((q ω - C ω : ℝ) : ℂ)‖ * ‖v ω‖) := fun ω => by
    have e : (ζ - C ω) * v ω - v' ω
        = ((ζ - q ω) * v ω - v' ω) + ((q ω - C ω : ℝ) : ℂ) * v ω := by push_cast; ring
    rw [e, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hν ω)
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul]
  -- Cauchy–Schwarz for the second sum
  have hcs : ∑ ω, ν ω * (‖((q ω - C ω : ℝ) : ℂ)‖ * ‖v ω‖)
      ≤ l2 ν (fun ω => ((q ω - C ω : ℝ) : ℂ)) * l2 ν v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ω => Real.sqrt (ν ω) * ‖((q ω - C ω : ℝ) : ℂ)‖) (fun ω => Real.sqrt (ν ω) * ‖v ω‖)
    have e1 : ∀ ω, Real.sqrt (ν ω) * ‖((q ω - C ω : ℝ) : ℂ)‖ * (Real.sqrt (ν ω) * ‖v ω‖)
        = ν ω * (‖((q ω - C ω : ℝ) : ℂ)‖ * ‖v ω‖) := fun ω => by
      have := Real.mul_self_sqrt (hν ω)
      calc Real.sqrt (ν ω) * ‖((q ω - C ω : ℝ) : ℂ)‖ * (Real.sqrt (ν ω) * ‖v ω‖)
          = (Real.sqrt (ν ω) * Real.sqrt (ν ω)) * (‖((q ω - C ω : ℝ) : ℂ)‖ * ‖v ω‖) := by ring
        _ = _ := by rw [this]
    have e2 : ∀ ω, (Real.sqrt (ν ω) * ‖((q ω - C ω : ℝ) : ℂ)‖) ^ 2
        = ν ω * ‖((q ω - C ω : ℝ) : ℂ)‖ ^ 2 := fun ω => by
      rw [mul_pow, Real.sq_sqrt (hν ω)]
    have e3 : ∀ ω, (Real.sqrt (ν ω) * ‖v ω‖) ^ 2 = ν ω * ‖v ω‖ ^ 2 := fun ω => by
      rw [mul_pow, Real.sq_sqrt (hν ω)]
    simp only [e1, e2, e3] at h
    have hS : 0 ≤ ∑ ω, ν ω * (‖((q ω - C ω : ℝ) : ℂ)‖ * ‖v ω‖) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hν ω) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    unfold l2
    beta_reduce
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun ω _ => mul_nonneg (hν ω) (sq_nonneg _))]
    rw [← Real.sqrt_sq hS]
    exact Real.sqrt_le_sqrt h
  unfold l1
  calc ∑ ω, ν ω * ‖(ζ - C ω) * v ω - v' ω‖
      ≤ ∑ ω, (ν ω * ‖(ζ - q ω) * v ω - v' ω‖ + ν ω * (‖((q ω - C ω : ℝ) : ℂ)‖ * ‖v ω‖)) :=
        Finset.sum_le_sum fun ω _ => hpt ω
    _ = ∑ ω, ν ω * ‖(ζ - q ω) * v ω - v' ω‖
        + ∑ ω, ν ω * (‖((q ω - C ω : ℝ) : ℂ)‖ * ‖v ω‖) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl hcs

end CriticalCounting.Nonlinear

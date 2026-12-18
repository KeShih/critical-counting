import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Moment/PowerMean: power means of the child norms (B4.1.7)

Lane L10 of the Prop 3.1 campaign. Paper (`critical-counting-walks.tex`, §9.1, tex 731–736):

> Indeed set `x_i = ‖Z_i‖`, `N_t = (E_i x_i^t)^{1/t}` and `q_1 = P_1/(P_1-1)`. Then
> `N_2² − N_r² ≤ Var x`, `N_r² − N_{q_1}² ≳ P_1^{-1} Var x`.
> For the second inequality normalize `max_i x_i = 1` unless all vanish. The derivative of
> `log N_t` is `t^{-2} Σ_i p_i log(d p_i)` where `p_i = x_i^t/Σ_j x_j^t`. Convexity bounds this
> below by `c Var(x^t) ≥ c' Var x` by comparison with the maximum. Integrate, using `N_t ≥ 1/d`
> and `r − q_1 ≳ P_1^{-1}`.

Contents (`E_i` = uniform average over `Fin d`):
* `pm t x = (E_i x_i^t)^{1/t}` (`N_t`), `varU x = E x² − (E x)²`;
* `mink_sum`: Minkowski's inequality for a finite sum of nonnegative functions (used again in
  `HolderRow` and `Phi`);
* (a) `pm_two_sub_le`: `N_2² − N_r² ≤ Var x` for `r ≥ 1`;
* (b) is in `PowerGap.lean`;
* `le_pm`, `pm_le_of_le`: `x_j/d ≤ N_t ≤ max x` (`t ≥ 1`).

No deviation (the gap (b) and its proof deviation are documented in `PowerGap.lean`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Moment

variable {d : ℕ}

/-- Power mean `N_t(x) = (E_i x_i^t)^{1/t}` over the `d` slots. -/
def pm (t : ℝ) (x : Fin d → ℝ) : ℝ := ((∑ i, x i ^ t) / d) ^ (1 / t)

/-- Uniform slot variance `Var x = E_i x_i² − (E_i x_i)²`. -/
def varU (x : Fin d → ℝ) : ℝ := (∑ i, x i ^ 2) / d - ((∑ i, x i) / d) ^ 2

/-! ### Minkowski's inequality for finite sums -/

/-- **Minkowski**: `‖Σ_k f_k‖_p ≤ Σ_k ‖f_k‖_p` for nonnegative functions on a finite set. -/
theorem mink_sum {κ ι : Type*} (s : Finset κ) (t : Finset ι) (f : κ → ι → ℝ)
    (hf : ∀ k x, 0 ≤ f k x) {p : ℝ} (hp : 1 ≤ p) :
    (∑ x ∈ t, (∑ k ∈ s, f k x) ^ p) ^ (1 / p) ≤ ∑ k ∈ s, (∑ x ∈ t, f k x ^ p) ^ (1 / p) := by
  classical
  have hp0 : p ≠ 0 := by linarith
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hp0, Real.zero_rpow (inv_ne_zero hp0)]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    refine (Real.Lp_add_le_of_nonneg t hp (fun x _ => hf a x)
      (fun x _ => sum_nonneg fun k _ => hf k x)).trans ?_
    linarith

section basic

variable [NeZero d]

lemma d_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))

lemma one_le_d : (1 : ℝ) ≤ d := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)

lemma sum_sq_sub (x : Fin d → ℝ) (c : ℝ) :
    ∑ i, (x i - c) ^ 2 = ∑ i, x i ^ 2 - 2 * c * ∑ i, x i + d * c ^ 2 := by
  have e : ∀ i, (x i - c) ^ 2 = x i ^ 2 + (-2 * c) * x i + c ^ 2 := fun i => by ring
  simp_rw [e]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `Var x = E(x − c)² − (E x − c)²`. -/
lemma varU_eq (x : Fin d → ℝ) (c : ℝ) :
    varU x = (∑ i, (x i - c) ^ 2) / d - ((∑ i, x i) / d - c) ^ 2 := by
  have hd := (d_pos (d := d)).ne'
  rw [varU, sum_sq_sub]
  field_simp
  ring

lemma varU_le (x : Fin d → ℝ) (c : ℝ) : varU x ≤ (∑ i, (x i - c) ^ 2) / d := by
  rw [varU_eq x c]; nlinarith [sq_nonneg ((∑ i, x i) / d - c)]

lemma varU_nonneg (x : Fin d → ℝ) : 0 ≤ varU x := by
  rw [varU_eq x ((∑ i, x i) / d), sub_self]
  have := d_pos (d := d)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  exact div_nonneg (sum_nonneg fun i _ => sq_nonneg _) this.le

lemma varU_smul (a : ℝ) (x : Fin d → ℝ) : varU (fun i => a * x i) = a ^ 2 * varU x := by
  unfold varU
  simp_rw [mul_pow]
  rw [← mul_sum, ← mul_sum]
  ring

/-- `Σ_{i,k} (x_i − x_k)² = 2 d² Var x`. -/
lemma sum_pairs (x : Fin d → ℝ) :
    ∑ i, ∑ k, (x i - x k) ^ 2 = 2 * (d : ℝ) ^ 2 * varU x := by
  have hd := (d_pos (d := d)).ne'
  have h : ∀ i, ∑ k, (x i - x k) ^ 2 = (d : ℝ) * x i ^ 2 - 2 * x i * ∑ k, x k + ∑ k, x k ^ 2 := by
    intro i
    have e : ∀ k, (x i - x k) ^ 2 = (x i ^ 2 + (-2 * x i) * x k) + x k ^ 2 := fun k => by ring
    simp_rw [e]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [h]
  have e2 : ∑ i, 2 * x i * ∑ k, x k = 2 * (∑ i, x i) ^ 2 := by
    rw [← sum_mul, ← mul_sum]; ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, e2]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold varU
  field_simp
  ring

/-- Comparison with one slot (used with the maximal slot): `Σ_k (x_j − x_k)² ≤ 2d² Var x`. -/
lemma sum_row_le_varU (x : Fin d → ℝ) (j : Fin d) :
    ∑ k, (x j - x k) ^ 2 ≤ 2 * (d : ℝ) ^ 2 * varU x := by
  rw [← sum_pairs]
  exact single_le_sum (f := fun i => ∑ k, (x i - x k) ^ 2)
    (fun i _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ j)

variable {x : Fin d → ℝ}

lemma sum_rpow_nonneg (hx : ∀ i, 0 ≤ x i) (t : ℝ) : 0 ≤ ∑ i, x i ^ t :=
  sum_nonneg fun i _ => rpow_nonneg (hx i) t

lemma avg_rpow_nonneg (hx : ∀ i, 0 ≤ x i) (t : ℝ) : 0 ≤ (∑ i, x i ^ t) / d :=
  div_nonneg (sum_rpow_nonneg hx t) d_pos.le

lemma pm_nonneg (hx : ∀ i, 0 ≤ x i) (t : ℝ) : 0 ≤ pm t x :=
  rpow_nonneg (avg_rpow_nonneg hx t) _

/-- `N_t^t = E x^t`. -/
lemma pm_rpow (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : t ≠ 0) : pm t x ^ t = (∑ i, x i ^ t) / d := by
  unfold pm
  rw [one_div, rpow_inv_rpow (avg_rpow_nonneg hx t) ht]

/-- `N_2² = E x²`. -/
lemma pm_sq_two (hx : ∀ i, 0 ≤ x i) : pm 2 x ^ 2 = (∑ i, x i ^ 2) / d := by
  have h := pm_rpow hx (t := 2) two_ne_zero
  rw [rpow_two] at h
  rw [h]
  congr 1
  exact sum_congr rfl fun i _ => rpow_two _

/-- `E x ≤ N_t` for `t ≥ 1` (power means increase). -/
lemma mean_le_pm (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 1 ≤ t) : (∑ i, x i) / d ≤ pm t x := by
  have hd := d_pos (d := d)
  have h := Real.arith_mean_le_rpow_mean univ (fun _ => (1 / d : ℝ)) x
    (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp) (fun i _ => hx i) ht
  have e1 : ∑ i, (1 / (d : ℝ)) * x i = (∑ i, x i) / d := by rw [← mul_sum]; ring
  have e2 : ∑ i, (1 / (d : ℝ)) * x i ^ t = (∑ i, x i ^ t) / d := by rw [← mul_sum]; ring
  rw [e1, e2] at h
  exact h

/-- `N_t ≤ M` if all `x_i ≤ M` (`t > 0`). -/
lemma pm_le_of_le (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t) {M : ℝ} (hM : ∀ i, x i ≤ M) :
    pm t x ≤ M := by
  have hd := d_pos (d := d)
  have hM0 : 0 ≤ M := (hx ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩).trans (hM _)
  have h1 : (∑ i, x i ^ t) / d ≤ M ^ t := by
    rw [div_le_iff₀ hd]
    calc ∑ i, x i ^ t ≤ ∑ _i : Fin d, M ^ t :=
          sum_le_sum fun i _ => rpow_le_rpow (hx i) (hM i) ht.le
      _ = M ^ t * d := by simp [mul_comm]
  unfold pm
  calc ((∑ i, x i ^ t) / d) ^ (1 / t) ≤ (M ^ t) ^ (1 / t) :=
        rpow_le_rpow (avg_rpow_nonneg hx t) h1 (by positivity)
    _ = M := by rw [one_div, rpow_rpow_inv hM0 ht.ne']

/-- `x_j / d ≤ N_t` for `t ≥ 1`. -/
lemma le_pm (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 1 ≤ t) (j : Fin d) : x j / d ≤ pm t x := by
  have hd := d_pos (d := d)
  have ht0 : 0 < t := by linarith
  have h1 : x j ^ t / d ≤ (∑ i, x i ^ t) / d :=
    div_le_div_of_nonneg_right
      (single_le_sum (f := fun i => x i ^ t) (fun i _ => rpow_nonneg (hx i) t) (mem_univ j)) hd.le
  have h2 : (x j ^ t / d) ^ (1 / t) ≤ pm t x :=
    rpow_le_rpow (div_nonneg (rpow_nonneg (hx j) t) hd.le) h1 (by positivity)
  have h3 : (x j ^ t / d) ^ (1 / t) = x j / (d : ℝ) ^ (1 / t) := by
    rw [div_rpow (rpow_nonneg (hx j) t) hd.le, one_div, rpow_rpow_inv (hx j) ht0.ne']
  have h4 : (d : ℝ) ^ (1 / t) ≤ d := by
    calc (d : ℝ) ^ (1 / t) ≤ (d : ℝ) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le one_le_d (by rw [div_le_one ht0]; exact ht)
      _ = d := rpow_one _
  have h5 : x j / d ≤ x j / (d : ℝ) ^ (1 / t) :=
    div_le_div_of_nonneg_left (hx j) (by positivity) h4
  rw [h3] at h2
  exact h5.trans h2

/-- **(B4.1.7 a)** `N_2² − N_r² ≤ Var x` for `r ≥ 1`. -/
theorem pm_two_sub_le (hx : ∀ i, 0 ≤ x i) {r : ℝ} (hr : 1 ≤ r) :
    pm 2 x ^ 2 - pm r x ^ 2 ≤ varU x := by
  have h1 := mean_le_pm hx hr
  have h0 : 0 ≤ (∑ i, x i) / d := div_nonneg (sum_nonneg fun i _ => hx i) d_pos.le
  have h2 : ((∑ i, x i) / d) ^ 2 ≤ pm r x ^ 2 := pow_le_pow_left₀ h0 h1 2
  rw [pm_sq_two hx, varU]
  linarith

end basic


end CriticalCounting.Walks.Prop31.Moment

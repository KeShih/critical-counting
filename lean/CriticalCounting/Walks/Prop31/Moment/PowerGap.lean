import CriticalCounting.Walks.Prop31.Moment.PowerMean

/-!
# Moment/PowerGap: the gap between two power means (B4.1.7 b)

Lane L10 of the Prop 3.1 campaign. Paper (`critical-counting-walks.tex`, §9.1, tex 731–736):

> `N_r² − N_{q_1}² ≳ P_1^{-1} Var x`. For the second inequality normalize `max_i x_i = 1` unless all
> vanish. The derivative of `log N_t` is `t^{-2} Σ_i p_i log(d p_i)` where `p_i = x_i^t/Σ_j x_j^t`.
> Convexity bounds this below by `c Var(x^t) ≥ c' Var x` by comparison with the maximum.
> Integrate, using `N_t ≥ 1/d` and `r − q_1 ≳ P_1^{-1}`.

Main statements:
* `pm_gap`: `N_r² − N_q² ≥ (r − q)/(16d³) · Var x` for `1 ≤ q ≤ r ≤ 2`, `x ≥ 0`;
* `rP P1 = 1 + 2/P_1`, `q1P P1 = P_1/(P_1 − 1)`, `exps_P1` (`1 ≤ q_1 ≤ r ≤ 2`, `r − q_1 ≥ 1/(2P_1)`
  for `P_1 ≥ 4`);
* `pm_gap_P1`: `N_r² − N_{q_1}² ≥ Var x/(32 d³ P_1)` for `P_1 ≥ 4`.

Deviation (proof only, no weakening): instead of differentiating `log N_t` and integrating, we use
the secant form of the same convexity: Gibbs' inequality `(r−q) E_p log x ≤ log(Σx^r/Σx^q)` gives
`log N_r − log N_q ≥ (r−q)/(rq) · KL(p‖unif)`, and `y log y ≥ (y − 1) + (√y − 1)²` gives
`KL ≥ Var(x^{q/2})/max x^q`; comparison with the maximum uses the tangent of the concave
`t ↦ t^{q/2}` at the maximum. Explicit constant `1/(32d³)` (the paper's `c`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Moment

variable {d : ℕ}

/-! ### The gap between two power means (B4.1.7 b) -/

section gap

variable [NeZero d] {x : Fin d → ℝ}

/-- `y log y ≥ (y − 1) + (√y − 1)²` for `y ≥ 0`. -/
lemma ylogy_ge {y : ℝ} (hy : 0 ≤ y) : (y - 1) + (√y - 1) ^ 2 ≤ y * log y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  · set s := √y with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr hy
    have hys : y = s ^ 2 := (Real.sq_sqrt hy.le).symm
    have hlog : log y = 2 * log s := by rw [hys, Real.log_pow]; push_cast; ring
    have h1 := Real.one_sub_inv_le_log_of_pos hs0
    have h2 : s - 1 ≤ s * log s := by
      have := mul_le_mul_of_nonneg_left h1 hs0.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hs0.ne'] at this; linarith
    rw [hlog, hys]
    nlinarith [mul_le_mul_of_nonneg_left h2 hs0.le]

/-- Gibbs' inequality in secant form: `(r − q) Σ x^q log x ≤ (Σ x^q) log(Σ x^r / Σ x^q)`. -/
lemma gibbs (hx : ∀ i, 0 ≤ x i) {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r)
    (hSq : 0 < ∑ i, x i ^ q) (hSr : 0 < ∑ i, x i ^ r) :
    (r - q) * ∑ i, x i ^ q * log (x i) ≤
      (∑ i, x i ^ q) * log ((∑ i, x i ^ r) / ∑ i, x i ^ q) := by
  set Sq := ∑ i, x i ^ q
  set Sr := ∑ i, x i ^ r
  set L := log (Sr / Sq) with hL
  have hr : 0 < r := hq.trans_le hqr
  have key : ∀ i, x i ^ q * ((r - q) * log (x i) - L) ≤ x i ^ r * (Sq / Sr) - x i ^ q := by
    intro i
    rcases (hx i).eq_or_lt with h0 | hpos
    · rw [← h0, zero_rpow hq.ne', zero_rpow hr.ne']; simp
    · have hu : 0 < x i ^ (r - q) * (Sq / Sr) := mul_pos (rpow_pos_of_pos hpos _) (div_pos hSq hSr)
      have hlog : log (x i ^ (r - q) * (Sq / Sr)) = (r - q) * log (x i) - L := by
        rw [log_mul (rpow_pos_of_pos hpos _).ne' (div_pos hSq hSr).ne', log_rpow hpos,
          log_div hSq.ne' hSr.ne', hL, log_div hSr.ne' hSq.ne']
        ring
      have h1 := log_le_sub_one_of_pos hu
      rw [hlog] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (rpow_pos_of_pos hpos q).le
      have h3 : x i ^ q * (x i ^ (r - q) * (Sq / Sr)) = x i ^ r * (Sq / Sr) := by
        rw [← mul_assoc, ← rpow_add hpos]; congr 2; ring
      nlinarith [h3]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [sum_sub_distrib, ← sum_mul] at hsum
  have e1 : ∑ i, x i ^ q * ((r - q) * log (x i) - L) =
      (r - q) * ∑ i, x i ^ q * log (x i) - Sq * L := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [mul_sum]; congr 1; exact sum_congr rfl fun i _ => by ring
  have e2 : Sr * (Sq / Sr) - Sq = 0 := by field_simp; ring
  rw [e1, e2] at hsum
  linarith

/-- KL lower bound: `d Var(x^{q/2}) ≤ Σ_i x_i^q log(x_i^q / A)`, `A = E x^q > 0`. -/
lemma kl_ge (hx : ∀ i, 0 ≤ x i) {q : ℝ} (hq : 0 < q) (hA : 0 < (∑ i, x i ^ q) / d) :
    d * varU (fun i => x i ^ (q / 2)) ≤
      ∑ i, x i ^ q * log (x i ^ q / ((∑ i, x i ^ q) / d)) := by
  set A := (∑ i, x i ^ q) / d with hAdef
  have hd := d_pos (d := d)
  set y : Fin d → ℝ := fun i => x i ^ q / A with hy
  have hy0 : ∀ i, 0 ≤ y i := fun i => div_nonneg (rpow_nonneg (hx i) q) hA.le
  have hsumy : ∑ i, y i = d := by
    simp only [hy, ← sum_div]
    rw [hAdef]; field_simp
    have : 0 < ∑ i, x i ^ q := by
      have := hA; rw [hAdef] at this; exact (div_pos_iff_of_pos_right hd).mp this
    field_simp
  have e1 : ∑ i, x i ^ q * log (y i) = A * ∑ i, y i * log (y i) := by
    rw [mul_sum]; congr 1; funext i
    simp only [hy]; field_simp
  have h2 : ∑ i, ((y i - 1) + (√(y i) - 1) ^ 2) ≤ ∑ i, y i * log (y i) :=
    sum_le_sum fun i _ => ylogy_ge (hy0 i)
  rw [sum_add_distrib, sum_sub_distrib, hsumy] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self,
    zero_add] at h2
  have h3 : varU (fun i => √(y i)) ≤ (∑ i, (√(y i) - 1) ^ 2) / d := varU_le _ 1
  have hsq : (fun i => √(y i)) = fun i => (√A)⁻¹ * x i ^ (q / 2) := by
    funext i
    simp only [hy]
    rw [Real.sqrt_div' _ hA.le, div_eq_inv_mul, Real.sqrt_eq_rpow (x i ^ q), ← rpow_mul (hx i)]
    congr 2; ring
  rw [hsq, varU_smul, inv_pow, Real.sq_sqrt hA.le] at h3
  have h4 : d * varU (fun i => x i ^ (q / 2)) ≤ A * ∑ i, (√(y i) - 1) ^ 2 := by
    rw [le_div_iff₀ hd] at h3
    have := mul_le_mul_of_nonneg_left h3 hA.le
    field_simp at this ⊢
    nlinarith [this]
  calc d * varU (fun i => x i ^ (q / 2)) ≤ A * ∑ i, (√(y i) - 1) ^ 2 := h4
    _ ≤ A * ∑ i, y i * log (y i) := mul_le_mul_of_nonneg_left h2 hA.le
    _ = _ := e1.symm

/-- Comparison with the maximum: `s² M^{2s−2} Var x ≤ 2d Var(x^s)` for `0 ≤ s ≤ 1`,
`M = x_j = max x > 0` (tangent of the concave `t ↦ t^s` at `M`). -/
lemma varU_rpow_ge (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (j : Fin d)
    (hj : ∀ k, x k ≤ x j) (hM : 0 < x j) :
    s ^ 2 * x j ^ (2 * s - 2) * varU x ≤ 2 * d * varU (fun i => x i ^ s) := by
  set M := x j
  have hd := d_pos (d := d)
  have hpt : ∀ k, s * M ^ (s - 1) * (M - x k) ≤ M ^ s - x k ^ s := by
    intro k
    have h1 : (1 + (x k / M - 1)) ^ s ≤ 1 + s * (x k / M - 1) :=
      rpow_one_add_le_one_add_mul_self (by linarith [div_nonneg (hx k) hM.le]) hs0 hs1
    rw [add_sub_cancel] at h1
    have h2 : x k ^ s = M ^ s * (x k / M) ^ s := by
      rw [← mul_rpow hM.le (div_nonneg (hx k) hM.le)]; congr 1; field_simp
    have h4 : M ^ (s - 1) * M = M ^ s := by rw [rpow_sub_one hM.ne']; field_simp
    have h4' : M ^ (s - 1) * x k = M ^ s * (x k / M) := by
      rw [rpow_sub_one hM.ne']; field_simp
    have h5 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hM.le s)
    have e : s * M ^ (s - 1) * (M - x k) = s * (M ^ (s - 1) * M) - s * (M ^ (s - 1) * x k) := by
      ring
    rw [e, h4, h4', h2]
    nlinarith [h5]
  have hsq : ∀ k, s ^ 2 * M ^ (2 * s - 2) * (M - x k) ^ 2 ≤ (M ^ s - x k ^ s) ^ 2 := by
    intro k
    have h0 : 0 ≤ s * M ^ (s - 1) * (M - x k) :=
      mul_nonneg (mul_nonneg hs0 (rpow_nonneg hM.le _)) (sub_nonneg.mpr (hj k))
    have e : s ^ 2 * M ^ (2 * s - 2) * (M - x k) ^ 2 = (s * M ^ (s - 1) * (M - x k)) ^ 2 := by
      have e' : M ^ (2 * s - 2) = (M ^ (s - 1)) ^ 2 := by
        rw [← rpow_natCast, ← rpow_mul hM.le]; congr 1; push_cast; ring
      rw [e']; ring
    rw [e]
    exact pow_le_pow_left₀ h0 (hpt k) 2
  have hrow := sum_row_le_varU (fun i => x i ^ s) j
  have hsum : s ^ 2 * M ^ (2 * s - 2) * ∑ k, (x k - M) ^ 2 ≤ ∑ k, (M ^ s - x k ^ s) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun k _ => by rw [show (x k - M) ^ 2 = (M - x k) ^ 2 by ring]; exact hsq k
  have hv := varU_le x M
  rw [le_div_iff₀ hd] at hv
  have hMp : 0 ≤ s ^ 2 * M ^ (2 * s - 2) := mul_nonneg (sq_nonneg s) (rpow_nonneg hM.le _)
  have h6 := mul_le_mul_of_nonneg_left hv hMp
  have h7 : s ^ 2 * M ^ (2 * s - 2) * varU x * d ≤ 2 * d ^ 2 * varU (fun i => x i ^ s) := by
    have : s ^ 2 * M ^ (2 * s - 2) * (varU x * d) ≤ s ^ 2 * M ^ (2 * s - 2) * ∑ k, (x k - M) ^ 2 :=
      h6
    linarith
  have : s ^ 2 * M ^ (2 * s - 2) * varU x * d ≤ (2 * d * varU (fun i => x i ^ s)) * d := by
    linarith
  exact le_of_mul_le_mul_right this hd

/-- **(B4.1.7 b)** `N_r² − N_q² ≥ (r − q)/(16d³) · Var x` for `1 ≤ q ≤ r ≤ 2`, `x ≥ 0`. -/
theorem pm_gap (hx : ∀ i, 0 ≤ x i) {q r : ℝ} (hq : 1 ≤ q) (hqr : q ≤ r) (hr : r ≤ 2) :
    (r - q) / (16 * (d : ℝ) ^ 3) * varU x ≤ pm r x ^ 2 - pm q x ^ 2 := by
  have hd := d_pos (d := d)
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨j, -, hj⟩ := exists_max_image univ x univ_nonempty
  set M := x j with hMdef
  rcases (hx j).eq_or_lt with hM0 | hM
  · have hz : ∀ i, x i = 0 := fun i => le_antisymm (hM0 ▸ hj i (mem_univ i)) (hx i)
    have hv : varU x = 0 := by simp [varU, hz]
    have hp : ∀ t : ℝ, t ≠ 0 → pm t x = 0 := by
      intro t ht; simp [pm, hz, zero_rpow ht, zero_rpow (inv_ne_zero ht)]
    rw [hv, hp r hr0.ne', hp q hq0.ne']; simp
  have hj' : ∀ k, x k ≤ M := fun k => hj k (mem_univ k)
  have hMne : M ≠ 0 := ne_of_gt hM
  set Sq := ∑ i, x i ^ q with hSq
  set Sr := ∑ i, x i ^ r with hSr
  have hSq0 : 0 < Sq := lt_of_lt_of_le (rpow_pos_of_pos hM q)
    (single_le_sum (f := fun i => x i ^ q) (fun i _ => rpow_nonneg (hx i) q) (mem_univ j))
  have hSr0 : 0 < Sr := lt_of_lt_of_le (rpow_pos_of_pos hM r)
    (single_le_sum (f := fun i => x i ^ r) (fun i _ => rpow_nonneg (hx i) r) (mem_univ j))
  set A := Sq / d with hA
  have hA0 : 0 < A := div_pos hSq0 hd
  set T := ∑ i, x i ^ q * log (x i) with hT
  set V := varU (fun i => x i ^ (q / 2)) with hV
  set Lsr := log (Sr / Sq) with hLsr
  set LA := log A with hLA
  -- Gibbs and KL
  have hG : (r - q) * T ≤ Sq * Lsr := gibbs hx hq0 hqr hSq0 hSr0
  have hK : d * V ≤ ∑ i, x i ^ q * log (x i ^ q / A) := kl_ge hx hq0 hA0
  have hrel : ∑ i, x i ^ q * log (x i ^ q / A) = q * T - Sq * LA := by
    rw [hT, mul_sum, hSq, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases (hx i).eq_or_lt with h0 | hpos
    · rw [← h0, zero_rpow hq0.ne']; ring
    · rw [log_div (rpow_pos_of_pos hpos q).ne' hA0.ne', log_rpow hpos]; ring
  rw [hrel] at hK
  -- the log of the ratio of the two power means
  have hpmr : pm r x = exp ((1 / r) * (Lsr + LA)) := by
    have hAr : 0 < Sr / d := div_pos hSr0 hd
    have e : log (Sr / d) = Lsr + LA := by
      rw [hLsr, hLA, ← log_mul (div_pos hSr0 hSq0).ne' hA0.ne']; congr 1; rw [hA]; field_simp
    rw [pm, rpow_def_of_pos hAr, e, mul_comm]
  have hpmq : pm q x = exp ((1 / q) * LA) := by
    rw [pm, rpow_def_of_pos hA0, mul_comm]
  set δ := (1 / r) * (Lsr + LA) - (1 / q) * LA with hδ
  have hδ1 : (r - q) * d * V ≤ r * q * Sq * δ := by
    have h1 : q * ((r - q) * T) ≤ q * (Sq * Lsr) := mul_le_mul_of_nonneg_left hG hq0.le
    have h2 : (r - q) * (d * V + Sq * LA) ≤ (r - q) * (q * T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e : r * q * Sq * δ = q * Sq * Lsr + q * Sq * LA - r * Sq * LA := by
      rw [hδ]; field_simp
    rw [e]; nlinarith [h1, h2]
  -- comparison with the maximum
  have hVge : M ^ q * varU x ≤ 8 * d * M ^ 2 * V := by
    have h := varU_rpow_ge hx (s := q / 2) (by linarith) (by linarith) j hj' hM
    have e : M ^ (2 * (q / 2) - 2) = M ^ q / M ^ 2 := by
      rw [show 2 * (q / 2) - 2 = q - 2 by ring, rpow_sub hM, rpow_two]
    rw [e] at h
    have hM2 : 0 < M ^ 2 := by positivity
    have hq4 : 1 / 4 ≤ (q / 2) ^ 2 := by nlinarith
    have hMq : 0 ≤ M ^ q / M ^ 2 * varU x :=
      mul_nonneg (div_nonneg (rpow_nonneg hM.le _) hM2.le) (varU_nonneg x)
    have h' : 1 / 4 * (M ^ q / M ^ 2 * varU x) ≤ 2 * d * V := by
      have := mul_le_mul_of_nonneg_right hq4 hMq
      linarith
    have e2 : M ^ q * varU x = M ^ 2 * (M ^ q / M ^ 2 * varU x) := by
      rw [← mul_assoc, mul_div_assoc', mul_comm (M ^ 2) (M ^ q), mul_div_assoc,
        div_self hM2.ne', mul_one]
    rw [e2]
    have := mul_le_mul_of_nonneg_left h' hM2.le
    linarith
  have hSqle : Sq ≤ d * M ^ q := by
    calc Sq ≤ ∑ _i : Fin d, M ^ q := sum_le_sum fun i _ => rpow_le_rpow (hx i) (hj' i) hq0.le
      _ = d * M ^ q := by simp
  have hrq : r * q ≤ 4 := by nlinarith
  have hvar := varU_nonneg x
  have hV0 : 0 ≤ V := varU_nonneg _
  -- lower bound on δ
  have hδ2 : (r - q) * varU x / (32 * d * M ^ 2) ≤ δ := by
    have hden : 0 < r * q * Sq := by positivity
    have hstep : (r - q) * varU x * (r * q * Sq) ≤ (r - q) * d * V * (32 * d * M ^ 2) := by
      have h1 : r * q * Sq ≤ 4 * (d * M ^ q) :=
        mul_le_mul hrq hSqle hSq0.le (by norm_num)
      have h2 : (r - q) * varU x * (r * q * Sq) ≤ (r - q) * varU x * (4 * (d * M ^ q)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) hvar)
      have h3 : 4 * d * (r - q) * (M ^ q * varU x) ≤ 4 * d * (r - q) * (8 * d * M ^ 2 * V) :=
        mul_le_mul_of_nonneg_left hVge (mul_nonneg (by positivity) (by linarith))
      have e1 : (r - q) * varU x * (4 * (d * M ^ q)) = 4 * d * (r - q) * (M ^ q * varU x) := by
        ring
      have e2 : 4 * d * (r - q) * (8 * d * M ^ 2 * V) = (r - q) * d * V * (32 * d * M ^ 2) := by
        ring
      linarith
    rw [div_le_iff₀ (by positivity)]
    have : (r - q) * varU x ≤ δ * (32 * d * M ^ 2) := by
      have h4 : (r - q) * varU x * (r * q * Sq) ≤ r * q * Sq * δ * (32 * d * M ^ 2) := by
        have := mul_le_mul_of_nonneg_right hδ1 (by positivity : (0 : ℝ) ≤ 32 * d * M ^ 2)
        linarith
      have h5 : (r - q) * varU x * (r * q * Sq) ≤ (δ * (32 * d * M ^ 2)) * (r * q * Sq) := by
        linarith
      exact le_of_mul_le_mul_right h5 hden
    linarith
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ2
  -- conclusion
  have hpq : M / d ≤ pm q x := le_pm hx hq j
  have hpq0 : 0 ≤ M / d := by positivity
  have hsq : pm r x ^ 2 - pm q x ^ 2 ≥ 2 * δ * pm q x ^ 2 := by
    have ee : pm r x ^ 2 = pm q x ^ 2 * exp (2 * δ) := by
      rw [hpmr, hpmq, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; rw [hδ]; push_cast; ring
    rw [ee]
    have := add_one_le_exp (2 * δ)
    nlinarith [sq_nonneg (pm q x)]
  have h6 : 2 * δ * (M / d) ^ 2 ≤ 2 * δ * pm q x ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpq0 hpq 2) (by linarith)
  have h7 : 2 * ((r - q) * varU x / (32 * d * M ^ 2)) * (M / d) ^ 2 ≤ 2 * δ * (M / d) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have e : 2 * ((r - q) * varU x / (32 * d * M ^ 2)) * (M / d) ^ 2 =
      (r - q) / (16 * (d : ℝ) ^ 3) * varU x := by
    field_simp; ring
  linarith

/-- The exponents of §9.1: `r = 1 + 2/P_1`. -/
def rP (P1 : ℕ) : ℝ := 1 + 2 / P1

/-- `q_1 = P_1/(P_1 − 1)`, the Hölder conjugate of `P_1`. -/
def q1P (P1 : ℕ) : ℝ := P1 / (P1 - 1)

lemma exps_P1 {P1 : ℕ} (hP : 4 ≤ P1) :
    1 ≤ q1P P1 ∧ q1P P1 ≤ rP P1 ∧ rP P1 ≤ 2 ∧ 1 / (2 * (P1 : ℝ)) ≤ rP P1 - q1P P1 := by
  have h4 : (4 : ℝ) ≤ P1 := by exact_mod_cast hP
  have h1 : (0 : ℝ) < (P1 : ℝ) - 1 := by linarith
  have hP0 : (0 : ℝ) < P1 := by linarith
  unfold q1P rP
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ h1]; linarith
  · rw [div_le_iff₀ h1]; field_simp; nlinarith
  · have : 2 / (P1 : ℝ) ≤ 1 := by rw [div_le_one hP0]; linarith
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have e : (1 + 2 / (P1 : ℝ) - P1 / (P1 - 1)) * (2 * P1) = 2 * ((P1 : ℝ) - 2) / (P1 - 1) := by
      field_simp; ring
    rw [e, le_div_iff₀ h1]; linarith

/-- **(B4.1.7 b), §9.1 exponents**: `N_r² − N_{q_1}² ≥ Var x / (32 d³ P_1)` for `P_1 ≥ 4`. -/
theorem pm_gap_P1 (hx : ∀ i, 0 ≤ x i) {P1 : ℕ} (hP : 4 ≤ P1) :
    varU x / (32 * (d : ℝ) ^ 3 * P1) ≤ pm (rP P1) x ^ 2 - pm (q1P P1) x ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := exps_P1 hP
  have hg := pm_gap hx h1 h2 h3
  have hd := d_pos (d := d)
  have hP0 : (0 : ℝ) < P1 := by have : (4 : ℝ) ≤ P1 := by exact_mod_cast hP
                                linarith
  have hv := varU_nonneg x
  have : varU x / (32 * (d : ℝ) ^ 3 * P1) ≤ (rP P1 - q1P P1) / (16 * (d : ℝ) ^ 3) * varU x := by
    have e : varU x / (32 * (d : ℝ) ^ 3 * P1) = 1 / (2 * (P1 : ℝ)) / (16 * (d : ℝ) ^ 3) * varU x := by
      field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h4 (by positivity)) hv
  linarith

end gap

end CriticalCounting.Walks.Prop31.Moment

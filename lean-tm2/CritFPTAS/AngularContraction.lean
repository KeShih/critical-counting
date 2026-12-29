import CritFPTAS.Basic

/-!
# Critical angular contraction (`proof/angles.md` Lemma 1; the `b = 2` core of `proof/clocks.md` (C5))

At a live row of the hard-core recursion with child occupancies `p_i ∈ [0,1)` (failed children have
`p_i = 0`), the parent occupancy at activity `λ` is `P = λ/(U + λ)` with `U = ∏(1-p_i)⁻¹`, and the
angular weights `w_i = d√(P p_i)` satisfy `E_i w_i² = d P ∑ p_i`. At the critical activity:

* `angular_N_ge`: `N(p) = ∏(1-p_i)⁻¹ + λ_c(1 - d∑p_i) ≥ (d/(d-1))^d/6 · ∑(p_i - 1/d)²`;
* `angular_contraction`: `E_i w_i² + (d/(d-1))^d ∑(p_i-1/d)²/(6(U+λ_c)) ≤ 1`;
* `angular_contraction_le`: `E_i w_i² ≤ 1` for every parent activity `0 ≤ λ ≤ λ_c`.

This is the inequality on which every critical moment bound of the candidate proof rests (angles.md
Theorem 2 → scale.md Theorem 3 → the stability hypothesis HYP-M). The proof here is new and
short: with `s_i = (p_i - 1/d)/q` one has `N = q^{-d}[∏(1-s_i)⁻¹ - 1 - ∑ s_i]`, and
`-log(1-s) ≥ s + s²/6` on `[-1,1)`. The parent activity must not exceed `λ_c`: at `λ = e·λ_c` the
analogous bound fails (reviewer W-N found `S₂ = 1.46` at `d = 2`), which is why the extension of
(C5) used in positive.md (F4) requires an untilted parent.
-/


open Real

namespace CritFPTAS

private lemma ang_hasDeriv (x : ℝ) (hx : x < 1) :
    HasDerivAt (fun s : ℝ => -Real.log (1 - s) - s - s ^ 2 / 6)
      (-((-1) / (1 - x)) - 1 - (2 * x) / 6) x := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h2 := (h1.log (by linarith)).neg
  have h3 := (hasDerivAt_pow 2 x).div_const 6
  have h := (h2.sub (hasDerivAt_id x)).sub h3
  have hf : ((-fun y => Real.log (1 - y)) - id - fun y => y ^ 2 / 6) =
      (fun s : ℝ => -Real.log (1 - s) - s - s ^ 2 / 6) := by
    funext y; simp
  rw [hf] at h
  refine h.congr_deriv ?_
  norm_num

theorem neg_log_one_sub_ge {s : ℝ} (h1 : -1 ≤ s) (h2 : s < 1) :
    s + s ^ 2 / 6 ≤ -Real.log (1 - s) := by
  set φ : ℝ → ℝ := fun s => -Real.log (1 - s) - s - s ^ 2 / 6 with hφ
  have hcont : ContinuousOn φ (Set.Icc (-1) (1/2 : ℝ) ∪ Set.Ico 0 1) := by
    intro x hx
    have : x < 1 := by rcases hx with h | h <;> [linarith [h.2]; exact h.2]
    exact (ang_hasDeriv x this).continuousAt.continuousWithinAt
  have hderiv : ∀ x, x < 1 → deriv φ x = x * (2 + x) / (3 * (1 - x)) := by
    intro x hx
    rw [(ang_hasDeriv x hx).deriv]
    have hne : (1 - x) ≠ 0 := by linarith
    field_simp
    ring
  -- monotone on [0,1)
  have hmono : MonotoneOn φ (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro x hx; exact (ang_hasDeriv x hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (ang_hasDeriv x hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [hderiv x hx.2]
      apply div_nonneg
      · nlinarith [hx.1]
      · nlinarith [hx.2]
  -- antitone on [-1,0]
  have hanti : AntitoneOn φ (Set.Icc (-1) 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
    · intro x hx; exact (ang_hasDeriv x (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (ang_hasDeriv x (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [hderiv x (by linarith [hx.2])]
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith [hx.1, hx.2]
      · nlinarith [hx.2]
  have h0 : φ 0 = 0 := by simp [hφ]
  have key : 0 ≤ φ s := by
    rcases le_total 0 s with hs | hs
    · have := hmono (Set.left_mem_Ico.2 (by norm_num)) ⟨hs, h2⟩ hs
      linarith
    · have := hanti ⟨h1, hs⟩ (Set.right_mem_Icc.2 (by norm_num)) hs
      linarith
  simp only [hφ] at key
  linarith

/-- `∏ (1 - s_i)⁻¹ ≥ 1 + ∑ s_i + (∑ s_i²)/6` for `s_i ∈ [-1, 1)`. -/
theorem prod_inv_one_sub_ge {d : ℕ} (s : Fin d → ℝ) (h1 : ∀ i, -1 ≤ s i) (h2 : ∀ i, s i < 1) :
    1 + ∑ i, s i + (∑ i, s i ^ 2) / 6 ≤ ∏ i, (1 - s i)⁻¹ := by
  have hpos : ∀ i, 0 < 1 - s i := fun i => by linarith [h2 i]
  have hprod : ∏ i, (1 - s i)⁻¹ = Real.exp (∑ i, -Real.log (1 - s i)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_neg, Real.exp_log (hpos i)]
  rw [hprod]
  have hsum : ∑ i, (s i + s i ^ 2 / 6) ≤ ∑ i, -Real.log (1 - s i) :=
    Finset.sum_le_sum fun i _ => neg_log_one_sub_ge (h1 i) (h2 i)
  have hexp := Real.add_one_le_exp (∑ i, (s i + s i ^ 2 / 6))
  calc 1 + ∑ i, s i + (∑ i, s i ^ 2) / 6 = ∑ i, (s i + s i ^ 2 / 6) + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_div]; ring
    _ ≤ Real.exp (∑ i, (s i + s i ^ 2 / 6)) := hexp
    _ ≤ Real.exp (∑ i, -Real.log (1 - s i)) := Real.exp_le_exp.2 hsum

/-- **Critical angular contraction, quadratic form** (`proof/angles.md` Lemma 1). For child
occupancies `p_i ∈ [0,1)`, `N(p) = ∏(1-p_i)⁻¹ + λ_c(1 - d∑p_i) ≥ (d/(d-1))^d/6 · ∑(p_i - 1/d)²`. -/
theorem angular_N_ge {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ i, p i < 1) :
    ((d : ℝ) / (d - 1)) ^ d / 6 * ∑ i, (p i - 1 / d) ^ 2 ≤
      (∏ i, (1 - p i)⁻¹) + lamc d * (1 - d * ∑ i, p i) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  have hq : qd d = ((d : ℝ) - 1) / d := rfl
  set q := qd d with hqdef
  have hqpos : 0 < q := qd_pos hd
  have hqle : q ≤ 1 := (qd_lt_one hd).le
  set s : Fin d → ℝ := fun i => (p i - 1 / d) / q with hs
  have hs1 : ∀ i, -1 ≤ s i := by
    intro i
    simp only [hs, hq]
    rw [le_div_iff₀ (by positivity)]
    have := h0 i
    have : 1 / (d : ℝ) ≤ ((d : ℝ) - 1) / d := by
      rw [div_le_div_iff_of_pos_right hdpos]; linarith
    nlinarith
  have hs2 : ∀ i, s i < 1 := by
    intro i
    simp only [hs, hq]
    rw [div_lt_one (by positivity)]
    have := h1 i
    have : (1 : ℝ) / d + ((d : ℝ) - 1) / d = 1 := by field_simp; ring
    linarith
  have hone : ∀ i, 1 - s i = (1 - p i) / q := by
    intro i; simp only [hs]; field_simp; rw [hq]; field_simp; ring
  have hP := prod_inv_one_sub_ge s hs1 hs2
  -- ∏ (1 - p i)⁻¹ = q^{-d} ∏ (1 - s i)⁻¹
  have hprod : ∏ i, (1 - p i)⁻¹ = (q⁻¹) ^ d * ∏ i, (1 - s i)⁻¹ := by
    have hc : (q⁻¹) ^ d = ∏ _i : Fin d, q⁻¹ := by simp
    rw [hc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hone i]
    have : 1 - p i ≠ 0 := by linarith [h1 i]
    field_simp
  -- λ(1 - d∑p) = -q^{-d}(1 + ∑ s)
  have hsum_s : ∑ i, s i = (∑ i, p i - 1) / q := by
    simp only [hs]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    field_simp
  have hqd : ((d : ℝ) / (d - 1)) = q⁻¹ := by rw [hq, inv_div]
  have hlam : lamc d * (1 - d * ∑ i, p i) = -((q⁻¹) ^ d * (1 + ∑ i, s i)) := by
    rw [hsum_s, ← hqd]
    simp only [lamc]
    rw [div_pow, pow_succ]
    have hq' : q = ((d : ℝ) - 1) / d := hq
    rw [hq']
    field_simp
    ring
  have hss : ∑ i, (p i - 1 / d) ^ 2 ≤ ∑ i, s i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [hs, div_pow]
    rw [le_div_iff₀ (by positivity)]
    have : q ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (p i - 1 / d)]
  rw [hprod, hlam, hqd]
  have hqpow : 0 ≤ (q⁻¹) ^ d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hP hqpow, mul_le_mul_of_nonneg_left hss hqpow]

/-- **Critical angular contraction** in the form `E_i w_i² ≤ 1` with deficit: with `U = ∏(1-p_i)⁻¹`
and parent occupancy `P = λ_c/(U + λ_c)` (= `λ_c∏z_i/(1+λ_c∏z_i)`, `z_i = 1 - p_i`), the angular
weights `w_i = d√(P p_i)` satisfy `E_i w_i² = d P ∑ p_i` and
`d P ∑ p_i + (d/(d-1))^d ∑(p_i - 1/d)² / (6(U + λ_c)) ≤ 1`. -/
theorem angular_contraction {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ i, p i < 1) :
    (d : ℝ) * (lamc d / ((∏ i, (1 - p i)⁻¹) + lamc d)) * ∑ i, p i +
      ((d : ℝ) / (d - 1)) ^ d / 6 * (∑ i, (p i - 1 / d) ^ 2) /
        ((∏ i, (1 - p i)⁻¹) + lamc d) ≤ 1 := by
  have hN := angular_N_ge hd p h0 h1
  have hU : 0 < ∏ i, (1 - p i)⁻¹ :=
    Finset.prod_pos fun i _ => inv_pos.2 (by linarith [h1 i])
  have hl := lamc_pos hd
  have hden : 0 < (∏ i, (1 - p i)⁻¹) + lamc d := by linarith
  have hrw : (d : ℝ) * (lamc d / ((∏ i, (1 - p i)⁻¹) + lamc d)) * ∑ i, p i +
      ((d : ℝ) / (d - 1)) ^ d / 6 * (∑ i, (p i - 1 / d) ^ 2) /
        ((∏ i, (1 - p i)⁻¹) + lamc d) =
      ((d : ℝ) * lamc d * ∑ i, p i + ((d : ℝ) / (d - 1)) ^ d / 6 * (∑ i, (p i - 1 / d) ^ 2)) /
        ((∏ i, (1 - p i)⁻¹) + lamc d) := by
    field_simp
  rw [hrw, div_le_one hden]
  linarith [hN]

/-- `E_i w_i² ≤ 1` for every parent activity `0 ≤ λ ≤ λ_c`. -/
theorem angular_contraction_le {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ i, p i < 1) {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d) :
    (d : ℝ) * (lam / ((∏ i, (1 - p i)⁻¹) + lam)) * ∑ i, p i ≤ 1 := by
  have hA := angular_contraction hd p h0 h1
  have hU : 0 < ∏ i, (1 - p i)⁻¹ :=
    Finset.prod_pos fun i _ => inv_pos.2 (by linarith [h1 i])
  have hlc := lamc_pos hd
  have hmono : lam / ((∏ i, (1 - p i)⁻¹) + lam) ≤ lamc d / ((∏ i, (1 - p i)⁻¹) + lamc d) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsum : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => h0 i
  have hdef : 0 ≤ ((d : ℝ) / (d - 1)) ^ d / 6 * (∑ i, (p i - 1 / d) ^ 2) /
      ((∏ i, (1 - p i)⁻¹) + lamc d) := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    apply div_nonneg _ (by linarith)
    apply mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (d : ℝ) * (lam / ((∏ i, (1 - p i)⁻¹) + lam)) * ∑ i, p i
      ≤ (d : ℝ) * (lamc d / ((∏ i, (1 - p i)⁻¹) + lamc d)) * ∑ i, p i := by
        gcongr
    _ ≤ 1 := by linarith

end CritFPTAS

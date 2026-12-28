import CritFPTAS.SCArmsDefsNodes

/-!
# SC-ARMS node [A6] `a6_alg`: proof (`a6_alg_proof`, the frozen type `A6Stmt d`)

arms.md (A6): "The exact product identity and error estimates are … These follow from the edge formula,
bounded vacancy denominators and `p(v)=a(v)(1−p(v^−))`." Pure algebra. Imports only the sorry-free
`SCArmsDefsNodes`.
-/

noncomputable section

namespace CritFPTAS
namespace SCArms

open Finset

/-- (A6)(i): the exact product identity. -/
theorem a6_prod (r : ℕ) (p : ℕ → ℝ) (hp : ∀ k ≤ r, 0 < p k ∧ p k < 1) :
    ∏ k ∈ range r, Real.sqrt (p k * p (k + 1) / ((1 - p k) * (1 - p (k + 1)))) =
      Real.sqrt (varB (p r) / varB (p 0)) * ∏ k ∈ range r, p k / (1 - p (k + 1)) := by
  induction r with
  | zero =>
    have h0 := hp 0 le_rfl
    have hv : varB (p 0) ≠ 0 := by
      unfold varB; exact mul_ne_zero h0.1.ne' (by linarith [h0.2])
    simp [div_self hv]
  | succ r ih =>
    have ih' := ih (fun k hk => hp k (Nat.le_succ_of_le hk))
    rw [prod_range_succ, prod_range_succ, ih']
    obtain ⟨a0, a1⟩ := hp 0 (Nat.zero_le _)
    obtain ⟨r0, r1⟩ := hp r (Nat.le_succ r)
    obtain ⟨s0, s1⟩ := hp (r + 1) le_rfl
    have hV0 : 0 < varB (p 0) := by unfold varB; exact mul_pos a0 (by linarith)
    have hVr : 0 ≤ varB (p r) / varB (p 0) := by
      unfold varB; exact div_nonneg (mul_nonneg r0.le (by linarith)) hV0.le
    have hVs : 0 ≤ varB (p (r + 1)) / varB (p 0) := by
      unfold varB; exact div_nonneg (mul_nonneg s0.le (by linarith)) hV0.le
    have hq : 0 ≤ p r / (1 - p (r + 1)) := div_nonneg r0.le (by linarith)
    have key : Real.sqrt (varB (p r) / varB (p 0)) *
        Real.sqrt (p r * p (r + 1) / ((1 - p r) * (1 - p (r + 1)))) =
        Real.sqrt (varB (p (r + 1)) / varB (p 0)) * (p r / (1 - p (r + 1))) := by
      rw [← Real.sqrt_mul hVr, ← Real.sqrt_sq hq, ← Real.sqrt_mul hVs]
      congr 1
      have h1 : (1 - p r) ≠ 0 := by linarith
      have h2 : (1 - p (r + 1)) ≠ 0 := by linarith
      have h3 : varB (p 0) ≠ 0 := hV0.ne'
      unfold varB at h3 ⊢
      field_simp
    calc Real.sqrt (varB (p r) / varB (p 0)) * (∏ k ∈ range r, p k / (1 - p (k + 1))) *
          Real.sqrt (p r * p (r + 1) / ((1 - p r) * (1 - p (r + 1))))
        = (Real.sqrt (varB (p r) / varB (p 0)) *
            Real.sqrt (p r * p (r + 1) / ((1 - p r) * (1 - p (r + 1))))) *
            ∏ k ∈ range r, p k / (1 - p (k + 1)) := by ring
      _ = _ := by rw [key]; ring

/-- (A6)(ii): the ratio comparison with bounded vacancy denominators. -/
theorem a6_ratio (d : ℕ) (Pb : ℝ) (hPb : Pb < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y x0 y0 : ℝ, 0 ≤ x → x ≤ Pb → 0 ≤ y → y ≤ Pb →
      0 ≤ x0 → x0 ≤ Pb → 0 ≤ y0 → y0 ≤ Pb →
        |x / (1 - y) - 1 / d| ≤ |x0 / (1 - y0) - 1 / d| + C * (|x - x0| + |y - y0|) := by
  have hq : 0 < 1 - Pb := by linarith
  refine ⟨1 / (1 - Pb) + 1 / (1 - Pb) ^ 2, by positivity,
    fun x y x0 y0 hx0 hx1 hy0 hy1 hx00 hx01 hy00 hy01 => ?_⟩
  have he : 1 - Pb ≤ 1 - y := by linarith
  have he0 : 1 - Pb ≤ 1 - y0 := by linarith
  have hepos : 0 < 1 - y := by linarith
  have he0pos : 0 < 1 - y0 := by linarith
  have hid : x / (1 - y) - x0 / (1 - y0) =
      (x - x0) / (1 - y) + x0 * (y - y0) / ((1 - y) * (1 - y0)) := by
    field_simp
    ring
  have h1 : |(x - x0) / (1 - y)| ≤ |x - x0| / (1 - Pb) := by
    rw [abs_div, abs_of_pos hepos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hq he
  have h2 : |x0 * (y - y0) / ((1 - y) * (1 - y0))| ≤ |y - y0| / (1 - Pb) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hx00, abs_of_pos (mul_pos hepos he0pos),
      div_le_div_iff₀ (mul_pos hepos he0pos) (by positivity)]
    have hprod : (1 - Pb) ^ 2 ≤ (1 - y) * (1 - y0) := by nlinarith
    have hx1' : x0 ≤ 1 := by linarith
    have ha := abs_nonneg (y - y0)
    calc x0 * |y - y0| * (1 - Pb) ^ 2 ≤ 1 * |y - y0| * (1 - Pb) ^ 2 := by gcongr
      _ ≤ |y - y0| * ((1 - y) * (1 - y0)) := by nlinarith
  have h3 : |x / (1 - y) - x0 / (1 - y0)| ≤ |x - x0| / (1 - Pb) + |y - y0| / (1 - Pb) ^ 2 := by
    rw [hid]; exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  have h4 : |x / (1 - y) - 1 / d| ≤ |x0 / (1 - y0) - 1 / d| + |x / (1 - y) - x0 / (1 - y0)| := by
    have := abs_add_le (x0 / (1 - y0) - 1 / d) (x / (1 - y) - x0 / (1 - y0))
    rw [show x0 / (1 - y0) - 1 / d + (x / (1 - y) - x0 / (1 - y0)) = x / (1 - y) - 1 / d by ring]
      at this
    exact this
  have h5 : |x - x0| / (1 - Pb) + |y - y0| / (1 - Pb) ^ 2 ≤
      (1 / (1 - Pb) + 1 / (1 - Pb) ^ 2) * (|x - x0| + |y - y0|) := by
    have hA := abs_nonneg (x - x0)
    have hB := abs_nonneg (y - y0)
    have hc1 : 0 ≤ 1 / (1 - Pb) := by positivity
    have hc2 : 0 ≤ 1 / (1 - Pb) ^ 2 := by positivity
    have e1 : |x - x0| / (1 - Pb) = 1 / (1 - Pb) * |x - x0| := by ring
    have e2 : |y - y0| / (1 - Pb) ^ 2 = 1 / (1 - Pb) ^ 2 * |y - y0| := by ring
    rw [e1, e2]
    nlinarith [mul_nonneg hc2 hA, mul_nonneg hc1 hB]
  linarith

/-- (A6)(iii): the endpoint telescoping `|p_0 − p₀| ≤ d^{−r}|p_r − p₀| + Σ_k d^{−k}|a_k − 1/d|`. -/
theorem a6_tele {d : ℕ} (hd : 2 ≤ d) (r : ℕ) (p : ℕ → ℝ) (hp : ∀ k ≤ r, 0 ≤ p k ∧ p k < 1) :
    |p 0 - pZero d| ≤ ((d : ℝ)⁻¹) ^ r * |p r - pZero d| +
      ∑ k ∈ range r, ((d : ℝ)⁻¹) ^ k * |p k / (1 - p (k + 1)) - 1 / d| := by
  have hd0 : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hstep : ∀ k, 0 ≤ p (k + 1) → p (k + 1) < 1 →
      |p k - pZero d| ≤ |p k / (1 - p (k + 1)) - 1 / d| + (d : ℝ)⁻¹ * |p (k + 1) - pZero d| := by
    intro k h0 h1
    have hne : (1 - p (k + 1)) ≠ 0 := by linarith
    have hid : p k - pZero d = (p k / (1 - p (k + 1)) - 1 / d) * (1 - p (k + 1)) -
        (d : ℝ)⁻¹ * (p (k + 1) - pZero d) := by
      unfold pZero
      field_simp
      ring
    rw [hid]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - p (k + 1)),
      abs_of_pos (inv_pos.2 hd0)]
    have ha := abs_nonneg (p k / (1 - p (k + 1)) - 1 / d)
    have : |p k / (1 - p (k + 1)) - 1 / d| * (1 - p (k + 1)) ≤ |p k / (1 - p (k + 1)) - 1 / d| := by
      nlinarith
    linarith
  induction r with
  | zero => simp
  | succ r ih =>
    have ih' := ih (fun k hk => hp k (Nat.le_succ_of_le hk))
    obtain ⟨s0, s1⟩ := hp (r + 1) le_rfl
    have hs := hstep r s0 s1
    have hpow : 0 ≤ ((d : ℝ)⁻¹) ^ r := pow_nonneg (inv_nonneg.2 hd0.le) _
    have hm := mul_le_mul_of_nonneg_left hs hpow
    rw [sum_range_succ, pow_succ]
    nlinarith

/-- **[A6] proved** (the frozen type `A6Stmt d`). -/
theorem a6_alg_proof {d : ℕ} (hd : 2 ≤ d) : A6Stmt d :=
  ⟨a6_prod, fun Pb hPb => a6_ratio d Pb hPb, fun r p hp => a6_tele hd r p hp⟩

end SCArms
end CritFPTAS

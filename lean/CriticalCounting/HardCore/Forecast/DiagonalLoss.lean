import CriticalCounting.HardCore.Forecast.NeutralDecay
import Mathlib.Analysis.Complex.Norm

/-!
# Backward real-diagonal row loss by a residual square (Appendix D.3, U8)

Use the original, unperturbed diagonal multipliers. They are real and
may have either sign. The child data may be complex. Write E for the
uniform slot average, q = E(k z), and λ = 1 − E k². Then exactly
  E |z|² − |q|² = E |z − k q|² + λ |q|².
This pays for the variance, while Cauchy pays for the weighted mean.
No division by λ or the energy is needed, even at a neutral row.

The coefficients satisfy two scalar bounds supplied by (U5), with r=B²,
c=1/(48 gapDen d), C=9d³. The result applies also to the real diagonal
part of backward (T1). It does not bound any lifted error or source term.

Integration notes (review). Scope (review 2026-12-13). `diagonal_row` proves the unlifted (U8) of Appendix D.3 (paper line ~1304) in the paper's normalization. Take a finite weighted space with weights μ_x ≥ 0, complex slot data Z_i(x), real multipliers k_i(x) of either sign, and B(x)² = r_x ≥ 0. If c·r_x ≤ 1 − E_i k_i(x)², (k_i(x) − 1)² ≤ C·r_x for every slot, and 0 ≤ c ≤ C, then c·e² ≤ (1+2C)·(E_i‖Z_i‖² − ‖Z′‖²). Here e² = E_i‖Z_i − m_Z‖² + ‖B m_Z‖², m_Z = E_i Z_i, Z′ = E_i k_i Z_i and ‖w‖² = Σ_x μ_x|w(x)|². The first-moment part of (U5) is not used. The same hypotheses are the real-diagonal part of backward (T1) (App. D.2). The proof uses the identity E|z|² − |q|² = E|z − kq|² + (1 − Ek²)|q|², not the paper's bound on |Z′|. The intended constants r = H_x² + H_y² + 1_{common deletion}, c = 1/(48 gapDen d), C = 9d³ come from `Control` in CalibratedChord.lean (Control.1 and Control.2.1; c ≤ C because gapDen d ≥ 1). That instantiation is not stated as a Lean theorem here. The module does not prove the lifted drift Z = E_i ã#_i Z_i, the two-sign perturbation bounds (A1)/(U6)/(U7), the comparison of Z with Z′ ((U9)), the source term b r0 or the D(Z) terms of (T1), the stop σ, or any tree-level consequence.

Contributed through the Dot helper handoff resumed-forecast-20261213/U8; rechecked here.
-/

noncomputable section

namespace CriticalCounting.AngularLoss.Residual

open Finset

variable {d : ℕ}

lemma real_identity (k z : Fin d → ℝ) :
    let q := slotAvg (fun i => k i * z i)
    slotAvg (fun i => z i ^ 2) - q ^ 2 =
      slotAvg (fun i => (z i - k i * q) ^ 2) +
        (1 - slotAvg (fun i => k i ^ 2)) * q ^ 2 := by
  intro q
  have he : (fun i => (z i - k i * q) ^ 2) =
      (fun i => z i ^ 2 - 2 * q * (k i * z i) + q ^ 2 * k i ^ 2) := by
    funext i; ring
  rw [he, slotAvg_add, slotAvg_sub, slotAvg_mul, slotAvg_mul]
  unfold q
  ring

private lemma shift (hd : 2 ≤ d) (z : Fin d → ℝ) (q : ℝ) :
    slotAvg (fun i => (z i - q) ^ 2) =
      slotAvg (fun i => z i ^ 2) - 2 * q * slotAvg z + q ^ 2 := by
  have he : (fun i => (z i - q) ^ 2) = (fun i => z i ^ 2 - 2 * q * z i + q ^ 2) := by
    funext i; ring
  rw [he, slotAvg_add, slotAvg_sub, slotAvg_mul, slotAvg_const hd]

/-- Cross-multiplied backward estimate. C bounds the *squared* slot deviations. -/
theorem real_row (hd : 2 ≤ d) {c C r : ℝ} (hc : 0 ≤ c) (hC : c ≤ C) (hr : 0 ≤ r)
    (k z : Fin d → ℝ) (hgap : c * r ≤ 1 - slotAvg (fun i => k i ^ 2))
    (hdev : slotAvg (fun i => (k i - 1) ^ 2) ≤ C * r) :
    c * (slotAvg (fun i => (z i - slotAvg z) ^ 2) + r * slotAvg z ^ 2) ≤
      (1 + 2 * C) * (slotAvg (fun i => z i ^ 2) - slotAvg (fun i => k i * z i) ^ 2) := by
  let q := slotAvg (fun i => k i * z i)
  let J := slotAvg (fun i => (z i - k i * q) ^ 2)
  let U := 1 - slotAvg (fun i => k i ^ 2)
  let D := slotAvg (fun i => z i ^ 2) - q ^ 2
  let V := slotAvg (fun i => (z i - slotAvg z) ^ 2)
  have hD : D = J + U * q ^ 2 := real_identity k z
  have hJ : 0 ≤ J := slotAvg_sq_nonneg (fun i => z i - k i * q)
  have hv : V ≤ slotAvg (fun i => (z i - q) ^ 2) := by
    unfold V
    rw [shift hd, shift hd]
    linarith only [sq_nonneg (slotAvg z - q)]
  have ht : ∀ i, (z i - q) ^ 2 ≤
      2 * (z i - k i * q) ^ 2 + 2 * q ^ 2 * (k i - 1) ^ 2 := by
    intro i
    linarith only [sq_nonneg (z i - k i * q - (k i - 1) * q)]
  have h := hv.trans (slotAvg_mono ht)
  rw [slotAvg_add, slotAvg_mul, slotAvg_mul] at h
  change V ≤ 2 * J + 2 * q ^ 2 * slotAvg (fun i => (k i - 1) ^ 2) at h
  have hu : c * slotAvg (fun i => (k i - 1) ^ 2) ≤ C * U := by
    calc
      _ ≤ c * (C * r) := mul_le_mul_of_nonneg_left hdev hc
      _ = C * (c * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap (hc.trans hC)
  have hvar : c * V ≤ 2 * C * D := by
    rw [hD]
    linarith only [mul_le_mul_of_nonneg_left h hc, mul_le_mul_of_nonneg_right hC hJ,
      mul_le_mul_of_nonneg_right hu (sq_nonneg q)]
  have hm : slotAvg z ^ 2 ≤ slotAvg (fun i => z i ^ 2) := by
    have hcs := slotAvg_cs (fun _ : Fin d => (1 : ℝ)) z
    simpa only [one_mul, one_pow, slotAvg_const hd] using hcs
  have hmean : c * r * slotAvg z ^ 2 ≤ D := by
    refine (mul_le_mul hgap hm (sq_nonneg _) ((mul_nonneg hc hr).trans hgap)).trans ?_
    unfold D q
    linarith only [slotAvg_cs k z]
  change c * (V + r * slotAvg z ^ 2) ≤ (1 + 2 * C) * D
  linarith only [hvar, hmean]

/-- Uniform complex mean in the same normalization as slotAvg. -/
def avgC (z : Fin d → ℂ) : ℂ :=
  ⟨slotAvg (fun i => (z i).re), slotAvg (fun i => (z i).im)⟩

private lemma split_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- Complex data reduce to two real rows with the same real multipliers. -/
theorem complex_row (hd : 2 ≤ d) {c C r : ℝ} (hc : 0 ≤ c) (hC : c ≤ C) (hr : 0 ≤ r)
    (k : Fin d → ℝ) (z : Fin d → ℂ) (hgap : c * r ≤ 1 - slotAvg (fun i => k i ^ 2))
    (hdev : slotAvg (fun i => (k i - 1) ^ 2) ≤ C * r) :
    c * (slotAvg (fun i => ‖z i - avgC z‖ ^ 2) + r * ‖avgC z‖ ^ 2) ≤
      (1 + 2 * C) * (slotAvg (fun i => ‖z i‖ ^ 2) -
        ‖avgC (fun i => (k i : ℂ) * z i)‖ ^ 2) := by
  have h₁ := real_row hd hc hC hr k (fun i => (z i).re) hgap hdev
  have h₂ := real_row hd hc hC hr k (fun i => (z i).im) hgap hdev
  simp only [split_sq, avgC, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    slotAvg_add]
  linarith only [h₁, h₂]

private lemma swap {ι : Type*} [Fintype ι] (μ : ι → ℝ) (f : ι → Fin d → ℝ) :
    slotAvg (fun i => ∑ x, μ x * f x i) = ∑ x, μ x * slotAvg (f x) := by
  unfold slotAvg
  rw [sum_comm, Finset.sum_div]
  exact sum_congr rfl fun x _ => by rw [← Finset.mul_sum, mul_div_assoc]

/-- (U8) for finite weighted diagonal rows. No normalization of μ is required. -/
theorem diagonal_row {ι : Type*} [Fintype ι] (hd : 2 ≤ d) {c C : ℝ}
    (hc : 0 ≤ c) (hC : c ≤ C) (μ r : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hr : ∀ x, 0 ≤ r x)
    (k : ι → Fin d → ℝ) (z : ι → Fin d → ℂ)
    (hgap : ∀ x, c * r x ≤ 1 - slotAvg (fun i => k x i ^ 2))
    (hdev : ∀ x i, (k x i - 1) ^ 2 ≤ C * r x) :
    c * (slotAvg (fun i => ∑ x, μ x * ‖z x i - avgC (z x)‖ ^ 2) +
      ∑ x, μ x * (r x * ‖avgC (z x)‖ ^ 2)) ≤
    (1 + 2 * C) * (slotAvg (fun i => ∑ x, μ x * ‖z x i‖ ^ 2) -
      ∑ x, μ x * ‖avgC (fun i => (k x i : ℂ) * z x i)‖ ^ 2) := by
  rw [swap μ (fun x i => ‖z x i - avgC (z x)‖ ^ 2),
    swap μ (fun x i => ‖z x i‖ ^ 2), ← sum_add_distrib, ← sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h := complex_row hd hc hC (hr x) (k x) (z x) (hgap x) (slotAvg_le_const hd _ (hdev x))
  linarith only [mul_le_mul_of_nonneg_left h (hμ x)]

end CriticalCounting.AngularLoss.Residual

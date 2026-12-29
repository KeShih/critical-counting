import CritFPTAS.SCSparseDefsNodes
import CritFPTAS.SCGenOrdPath
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# SPARSE-CORE node [S8] `s8_decay`: proof of `S8Stmt d` from `ZFStmt d` and `RPCStmt d`

Source: `proof/sparse.md:98-100`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SimpleGraph SCForest SCArms

/-! ## 1. Complex angles, square roots, and hyperbolic bounds near ℝ -/

private def s8_csech (ζ : ℂ) : ℂ := (Complex.cosh ζ)⁻¹

private def s8_csqrt1 (w : ℂ) : ℂ := Complex.exp (Complex.log (w ^ 2 + 1) / 2)

private def s8_casinh (w : ℂ) : ℂ := Complex.log (w + s8_csqrt1 w)

private def s8_csqrt (r : ℂ) : ℂ := if r = 0 then 0 else Complex.exp (Complex.log r / 2)

private def s8_cAng (w : ℂ) : ℂ := s8_casinh (s8_csqrt (1 / w - 1))

private def s8_angFc (lam : ℝ) {k : ℕ} (z : Fin k → ℂ) : ℂ :=
  s8_casinh ((Real.sqrt lam : ℂ) * ∏ i, s8_csech (z i))

private lemma s8_csqrt_sq (r : ℂ) : s8_csqrt r ^ 2 = r := by
  unfold s8_csqrt
  split_ifs with hr
  · simp [hr]
  · rw [← Complex.exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log hr]

private lemma s8_csqrt_re_nonneg (r : ℂ) : 0 ≤ (s8_csqrt r).re := by
  unfold s8_csqrt
  split_ifs with hr
  · simp
  · rw [Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have him : (Complex.log r / 2).im = Complex.arg r / 2 := by
      rw [Complex.div_ofNat_im, Complex.log_im]
    rw [him]
    apply Real.cos_nonneg_of_mem_Icc
    have h1 := Complex.neg_pi_lt_arg r
    have h2 := Complex.arg_le_pi r
    constructor <;> linarith

private lemma s8_csqrt_eq_of_sq_re_pos {r w : ℂ} (hsq : w ^ 2 = r) (hre : 0 < w.re) :
    s8_csqrt r = w := by
  have hmul : (s8_csqrt r - w) * (s8_csqrt r + w) = 0 := by
    have : (s8_csqrt r - w) * (s8_csqrt r + w) = s8_csqrt r ^ 2 - w ^ 2 := by ring
    rw [this, s8_csqrt_sq, hsq, sub_self]
  rcases mul_eq_zero.1 hmul with h1 | h2
  · exact sub_eq_zero.1 h1
  · exfalso
    have h3 : s8_csqrt r = -w := eq_neg_of_add_eq_zero_left h2
    have h4 := s8_csqrt_re_nonneg r
    rw [h3, Complex.neg_re] at h4
    linarith

private lemma s8_csqrt_ofReal {r : ℝ} (hr : 0 ≤ r) :
    s8_csqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [s8_csqrt]
  · refine s8_csqrt_eq_of_sq_re_pos ?_ ?_
    · rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
    · simpa using Real.sqrt_pos.2 hpos

private lemma s8_norm_csqrt_sub_sqrt_le (r : ℂ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ‖s8_csqrt r - (Real.sqrt r₀ : ℂ)‖ ≤ Real.sqrt ‖r - (r₀ : ℂ)‖ := by
  set s := s8_csqrt r
  set a := Real.sqrt r₀
  have ha : 0 ≤ a := Real.sqrt_nonneg r₀
  have hsre : 0 ≤ s.re := s8_csqrt_re_nonneg r
  have hle : ‖s - (a : ℂ)‖ ≤ ‖s + (a : ℂ)‖ := by
    have hsq : ‖s - (a : ℂ)‖ ^ 2 ≤ ‖s + (a : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.sub_im, Complex.add_im,
        Complex.ofReal_im, sub_zero, add_zero]
      nlinarith
    nlinarith [norm_nonneg (s - (a : ℂ)), norm_nonneg (s + (a : ℂ))]
  have hsq2 : ‖s - (a : ℂ)‖ ^ 2 ≤ ‖r - (r₀ : ℂ)‖ := by
    calc ‖s - (a : ℂ)‖ ^ 2 = ‖s - (a : ℂ)‖ * ‖s - (a : ℂ)‖ := sq _
      _ ≤ ‖s - (a : ℂ)‖ * ‖s + (a : ℂ)‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = ‖(s - (a : ℂ)) * (s + (a : ℂ))‖ := (norm_mul _ _).symm
      _ = ‖s ^ 2 - (a : ℂ) ^ 2‖ := by congr 1; ring
      _ = ‖r - (r₀ : ℂ)‖ := by rw [s8_csqrt_sq, ← Complex.ofReal_pow, Real.sq_sqrt hr₀]
  calc ‖s - (a : ℂ)‖ = Real.sqrt (‖s - (a : ℂ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ‖r - (r₀ : ℂ)‖ := Real.sqrt_le_sqrt hsq2

private lemma s8_csech_ofReal (x : ℝ) : s8_csech (x : ℂ) = (((Real.cosh x)⁻¹ : ℝ) : ℂ) := by
  simp [s8_csech, ← Complex.ofReal_cosh]

private lemma s8_casinh_ofReal (r : ℝ) : s8_casinh (r : ℂ) = (Real.arsinh r : ℂ) := by
  have hu : (0 : ℝ) < r ^ 2 + 1 := by positivity
  have e : Real.sqrt (1 + r ^ 2) = Real.exp (Real.log (r ^ 2 + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), add_comm]; ring_nf
  have h1 : s8_csqrt1 (r : ℂ) = ((Real.sqrt (1 + r ^ 2) : ℝ) : ℂ) := by
    unfold s8_csqrt1
    have : (r : ℂ) ^ 2 + 1 = ((r ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_log hu.le, e, Complex.ofReal_exp]
    push_cast; ring_nf
  have hpos : 0 ≤ r + Real.sqrt (1 + r ^ 2) := by
    rw [← Real.exp_arsinh]; exact (Real.exp_pos _).le
  unfold s8_casinh
  rw [h1, ← Complex.ofReal_add, ← Complex.ofReal_log hpos]
  rfl

private lemma s8_cAng_ofReal {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    s8_cAng (w : ℂ) = (am_ang w : ℂ) := by
  unfold s8_cAng am_ang
  have hnn : 0 ≤ 1 / w - 1 := by rw [sub_nonneg, le_div_iff₀ hw0]; linarith
  have heq : (1 : ℂ) / (w : ℂ) - 1 = ((1 / w - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [heq, s8_csqrt_ofReal hnn, s8_casinh_ofReal]

private lemma s8_cAng_one : s8_cAng 1 = 0 := by
  have h := s8_cAng_ofReal zero_lt_one le_rfl
  simpa [am_ang_one] using h

private lemma s8_angFc_ofReal (lam : ℝ) {k : ℕ} (x : Fin k → ℝ) :
    s8_angFc lam (fun i => (x i : ℂ)) = (CriticalCounting.angF lam x : ℂ) := by
  unfold s8_angFc CriticalCounting.angF
  simp_rw [s8_csech_ofReal]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, s8_casinh_ofReal]

private lemma s8_angFc_zero {k : ℕ} (z : Fin k → ℂ) : s8_angFc 0 z = 0 := by
  unfold s8_angFc
  simp only [Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
  have h := s8_casinh_ofReal 0
  simpa using h

private lemma s8_sq_add_one_mem_slitPlane_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    w ^ 2 + 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    have : (w ^ 2 + 1).re = w.re ^ 2 - w.im ^ 2 + 1 := by simp [sq]
    rw [this, him]; nlinarith [sq_nonneg w.re]
  · right
    have : (w ^ 2 + 1).im = 2 * w.re * w.im := by simp [sq]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') him

private lemma s8_re_csqrt1_pos {w : ℂ} (h1 : w ^ 2 + 1 ∈ Complex.slitPlane) :
    0 < (s8_csqrt1 w).re := by
  unfold s8_csqrt1
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) ?_
  rw [Complex.mem_slitPlane_iff_arg] at h1
  have ha1 := Complex.neg_pi_lt_arg (w ^ 2 + 1)
  have ha2 : Complex.arg (w ^ 2 + 1) < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) h1.1
  have him : (Complex.log (w ^ 2 + 1) / 2).im = Complex.arg (w ^ 2 + 1) / 2 := by
    rw [Complex.div_ofNat_im, Complex.log_im]
  rw [him]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith

private lemma s8_csqrt1_sq {w : ℂ} (h1 : w ^ 2 + 1 ∈ Complex.slitPlane) :
    s8_csqrt1 w ^ 2 = w ^ 2 + 1 := by
  unfold s8_csqrt1
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log (Complex.slitPlane_ne_zero h1)]

private lemma s8_csqrt1_ne_zero (w : ℂ) : s8_csqrt1 w ≠ 0 := Complex.exp_ne_zero _

private lemma s8_hasDerivAt_casinh {w : ℂ} (h1 : w ^ 2 + 1 ∈ Complex.slitPlane)
    (h2 : w + s8_csqrt1 w ∈ Complex.slitPlane) :
    HasDerivAt s8_casinh (s8_csqrt1 w)⁻¹ w := by
  have h1ne : w ^ 2 + 1 ≠ 0 := Complex.slitPlane_ne_zero h1
  have hne : s8_csqrt1 w ≠ 0 := s8_csqrt1_ne_zero w
  have hne2 : w + s8_csqrt1 w ≠ 0 := Complex.slitPlane_ne_zero h2
  have hd1 : HasDerivAt (fun u : ℂ => u ^ 2 + 1) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).add_const (1 : ℂ)
  have hlog : HasDerivAt (fun u : ℂ => Complex.log (u ^ 2 + 1))
      ((w ^ 2 + 1)⁻¹ * (2 * w)) w := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_log h1).comp w hd1
  have hd2 : HasDerivAt (fun u : ℂ => Complex.log (u ^ 2 + 1) / 2) (w / (w ^ 2 + 1)) w :=
    (hlog.div_const (2 : ℂ)).congr_deriv (by field_simp)
  have hd3 : HasDerivAt s8_csqrt1 (w / s8_csqrt1 w) w :=
    hd2.cexp.congr_deriv (by
      change s8_csqrt1 w * (w / (w ^ 2 + 1)) = w / s8_csqrt1 w
      rw [← s8_csqrt1_sq h1]; field_simp)
  have hd4 : HasDerivAt (fun u : ℂ => u + s8_csqrt1 u) (1 + w / s8_csqrt1 w) w :=
    (hasDerivAt_id w).add hd3
  exact ((Complex.hasDerivAt_log h2).comp w hd4).congr_deriv (by field_simp; ring)

private lemma s8_cosh_casinh_sq {w : ℂ} (h1 : w ^ 2 + 1 ∈ Complex.slitPlane)
    (h2 : w + s8_csqrt1 w ∈ Complex.slitPlane) :
    Complex.cosh (s8_casinh w) ^ 2 = w ^ 2 + 1 := by
  set q := s8_csqrt1 w
  have hq2 : q ^ 2 = w ^ 2 + 1 := s8_csqrt1_sq h1
  have hne : w + q ≠ 0 := Complex.slitPlane_ne_zero h2
  have hexp : Complex.exp (s8_casinh w) = w + q := Complex.exp_log hne
  have hexpn : Complex.exp (-s8_casinh w) = q - w := by
    rw [Complex.exp_neg, hexp]
    have hmul : (w + q) * (q - w) = 1 := by
      have : (w + q) * (q - w) = q ^ 2 - w ^ 2 := by ring
      rw [this, hq2]; ring
    exact inv_eq_of_mul_eq_one_right hmul
  have hcosh : Complex.cosh (s8_casinh w) = q := by
    rw [Complex.cosh, hexp, hexpn]; ring
  rw [hcosh, hq2]

private lemma s8_casinh_lip_re_nonneg {w : ℂ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hwre : 0 ≤ w.re)
    (hwim : |w.im| ≤ 1 / 4) :
    ‖s8_casinh w - s8_casinh (r₀ : ℂ)‖ ≤ 2 * ‖w - (r₀ : ℂ)‖ := by
  set Δ := w - (r₀ : ℂ) with hΔ
  set g : ℂ → ℂ := fun z => s8_casinh ((r₀ : ℂ) + z * Δ) with hg
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => g (t : ℂ))
        ((s8_csqrt1 ((r₀ : ℂ) + (t : ℂ) * Δ))⁻¹ * Δ) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    set u := (r₀ : ℂ) + (t : ℂ) * Δ with hu
    have hure : 0 ≤ u.re := by
      have : u.re = (1 - t) * r₀ + t * w.re := by
        simp [hu, hΔ]; ring
      rw [this]; nlinarith [ht.1, ht.2]
    have huim : |u.im| ≤ 1 / 4 := by
      have : u.im = t * w.im := by simp [hu, hΔ]
      rw [this, abs_mul, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg w.im]
    have hsqre : 15 / 16 ≤ (u ^ 2 + 1).re := by
      have : (u ^ 2 + 1).re = u.re ^ 2 - u.im ^ 2 + 1 := by simp [sq]
      rw [this]
      have : u.im ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u.im]
      nlinarith [sq_nonneg u.re]
    have h1 : u ^ 2 + 1 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (by linarith))
    have h2 : u + s8_csqrt1 u ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (by rw [Complex.add_re]; linarith [s8_re_csqrt1_pos h1]))
    have hlin : HasDerivAt (fun z : ℂ => (r₀ : ℂ) + z * Δ) Δ (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const Δ).const_add (r₀ : ℂ)
    exact (((s8_hasDerivAt_casinh h1 h2).comp (t : ℂ) hlin).comp_ofReal).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(s8_csqrt1 ((r₀ : ℂ) + (t : ℂ) * Δ))⁻¹ * Δ‖ ≤ 2 * ‖Δ‖ := by
    intro t ht
    set u := (r₀ : ℂ) + (t : ℂ) * Δ with hu
    have huim : |u.im| ≤ 1 / 4 := by
      have : u.im = t * w.im := by simp [hu, hΔ]
      rw [this, abs_mul, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg w.im]
    have hsqre : 15 / 16 ≤ (u ^ 2 + 1).re := by
      have : (u ^ 2 + 1).re = u.re ^ 2 - u.im ^ 2 + 1 := by simp [sq]
      rw [this]
      have : u.im ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u.im]
      nlinarith [sq_nonneg u.re]
    have h1 : u ^ 2 + 1 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (by linarith))
    have hqnorm : (1 / 2 : ℝ) ≤ ‖s8_csqrt1 u‖ := by
      have hsq : ‖s8_csqrt1 u‖ ^ 2 = ‖u ^ 2 + 1‖ := by
        rw [← norm_pow, s8_csqrt1_sq h1]
      have hre : 15 / 16 ≤ ‖u ^ 2 + 1‖ :=
        hsqre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      nlinarith [norm_nonneg (s8_csqrt1 u)]
    rw [norm_mul, norm_inv]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have h1 : g (1 : ℂ) = s8_casinh w := by simp [hg, hΔ]
  have h0 : g (0 : ℂ) = s8_casinh (r₀ : ℂ) := by simp [hg]
  simpa [h1, h0] using hmvt

private lemma s8_norm_cosh_sub_one_le {h : ℂ} (hh : ‖h‖ ≤ 1) :
    ‖Complex.cosh h - 1‖ ≤ 2 * ‖h‖ := by
  have he : Complex.cosh h - 1 = ((Complex.exp h - 1) + (Complex.exp (-h) - 1)) / 2 := by
    rw [Complex.cosh]; ring
  rw [he, norm_div, Complex.norm_ofNat]
  have h1 := Complex.norm_exp_sub_one_le hh
  have h2 := Complex.norm_exp_sub_one_le (x := -h) (by simpa using hh)
  rw [norm_neg] at h2
  have h3 := norm_add_le (Complex.exp h - 1) (Complex.exp (-h) - 1)
  linarith

private lemma s8_norm_sinh_le {h : ℂ} (hh : ‖h‖ ≤ 1) :
    ‖Complex.sinh h‖ ≤ 2 * ‖h‖ := by
  have he : Complex.sinh h = ((Complex.exp h - 1) - (Complex.exp (-h) - 1)) / 2 := by
    rw [Complex.sinh]; ring
  rw [he, norm_div, Complex.norm_ofNat]
  have h1 := Complex.norm_exp_sub_one_le hh
  have h2 := Complex.norm_exp_sub_one_le (x := -h) (by simpa using hh)
  rw [norm_neg] at h2
  have h3 := norm_sub_le (Complex.exp h - 1) (Complex.exp (-h) - 1)
  linarith

private lemma s8_cosh_ratio_sub_one {x : ℝ} {h : ℂ} (hh : ‖h‖ ≤ 1 / 8) :
    ‖Complex.cosh ((x : ℂ) + h) / Complex.cosh (x : ℂ) - 1‖ ≤ 4 * ‖h‖ := by
  have hcx : Complex.cosh (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]; exact Complex.ofReal_ne_zero.2 (Real.cosh_pos x).ne'
  have he : Complex.cosh ((x : ℂ) + h) / Complex.cosh (x : ℂ) - 1 =
      (Complex.cosh h - 1) + (Real.tanh x : ℂ) * Complex.sinh h := by
    rw [Complex.cosh_add, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div,
      Complex.ofReal_sinh, Complex.ofReal_cosh]
    field_simp; ring
  rw [he]
  have h1 := s8_norm_cosh_sub_one_le (h := h) (by linarith)
  have h2 := s8_norm_sinh_le (h := h) (by linarith)
  have ht : ‖(Real.tanh x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (Real.abs_tanh_lt_one x).le
  calc ‖(Complex.cosh h - 1) + (Real.tanh x : ℂ) * Complex.sinh h‖
      ≤ ‖Complex.cosh h - 1‖ + ‖(Real.tanh x : ℂ) * Complex.sinh h‖ := norm_add_le _ _
    _ = ‖Complex.cosh h - 1‖ + ‖(Real.tanh x : ℂ)‖ * ‖Complex.sinh h‖ := by rw [norm_mul]
    _ ≤ 2 * ‖h‖ + 1 * (2 * ‖h‖) := add_le_add h1 (mul_le_mul ht h2 (norm_nonneg _) zero_le_one)
    _ = 4 * ‖h‖ := by ring

private lemma s8_cosh_ratio_ge_half {x : ℝ} {h : ℂ} (hh : ‖h‖ ≤ 1 / 8) :
    (1 / 2 : ℝ) ≤ ‖Complex.cosh ((x : ℂ) + h) / Complex.cosh (x : ℂ)‖ := by
  have h1 := s8_cosh_ratio_sub_one (x := x) hh
  have h2 := norm_sub_norm_le (1 : ℂ) (Complex.cosh ((x : ℂ) + h) / Complex.cosh (x : ℂ))
  rw [norm_one, norm_sub_rev] at h2
  linarith

private lemma s8_cosh_ne_zero_near_real {x : ℝ} {h : ℂ} (hh : ‖h‖ ≤ 1 / 8) :
    Complex.cosh ((x : ℂ) + h) ≠ 0 := by
  have h1 := s8_cosh_ratio_ge_half (x := x) hh
  intro hc
  rw [hc, zero_div, norm_zero] at h1
  linarith

private lemma s8_inv_cosh_ratio_sub_one {x : ℝ} {h : ℂ} (hh : ‖h‖ ≤ 1 / 8) :
    ‖s8_csech ((x : ℂ) + h) * Complex.cosh (x : ℂ) - 1‖ ≤ 8 * ‖h‖ := by
  have hne := s8_cosh_ne_zero_near_real (x := x) hh
  have hcx : Complex.cosh (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]; exact Complex.ofReal_ne_zero.2 (Real.cosh_pos x).ne'
  set r := Complex.cosh ((x : ℂ) + h) / Complex.cosh (x : ℂ) with hr
  have hrpos : (1 / 2 : ℝ) ≤ ‖r‖ := s8_cosh_ratio_ge_half hh
  have hrne : r ≠ 0 := norm_pos_iff.1 (by linarith)
  have he : s8_csech ((x : ℂ) + h) * Complex.cosh (x : ℂ) - 1 = -(r - 1) / r := by
    unfold s8_csech; rw [hr]; field_simp; ring
  rw [he, norm_div, norm_neg, div_le_iff₀ (by linarith)]
  have h1 := s8_cosh_ratio_sub_one (x := x) hh
  nlinarith [norm_nonneg h]

private lemma s8_norm_tanh_sub_real_le {x : ℝ} {h : ℂ} (hh : ‖h‖ ≤ 1 / 8) :
    ‖Complex.tanh ((x : ℂ) + h) - (Real.tanh x : ℂ)‖ ≤ 4 * ‖h‖ := by
  have hne := s8_cosh_ne_zero_near_real (x := x) hh
  have hcx : Complex.cosh (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]; exact Complex.ofReal_ne_zero.2 (Real.cosh_pos x).ne'
  have he : Complex.tanh ((x : ℂ) + h) - (Real.tanh x : ℂ) =
      Complex.sinh h / (Complex.cosh ((x : ℂ) + h) * Complex.cosh (x : ℂ)) := by
    rw [Complex.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div,
      Complex.ofReal_sinh, Complex.ofReal_cosh, div_sub_div _ _ hne hcx]
    congr 1
    rw [Complex.sinh_add, Complex.cosh_add]
    have hcs := Complex.cosh_sq_sub_sinh_sq (x : ℂ)
    linear_combination Complex.sinh h * hcs
  rw [he, norm_div, norm_mul]
  have hcx1 : (1 : ℝ) ≤ ‖Complex.cosh (x : ℂ)‖ := by
    rw [← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos x)]
    exact Real.one_le_cosh x
  have hr := s8_cosh_ratio_ge_half (x := x) hh
  rw [norm_div, le_div_iff₀ (by linarith)] at hr
  have hden : (1 / 2 : ℝ) ≤ ‖Complex.cosh ((x : ℂ) + h)‖ * ‖Complex.cosh (x : ℂ)‖ := by
    nlinarith [norm_nonneg (Complex.cosh ((x : ℂ) + h))]
  rw [div_le_iff₀ (by linarith)]
  have hs := s8_norm_sinh_le (by linarith : ‖h‖ ≤ 1)
  nlinarith [norm_nonneg h]

private lemma s8_norm_csech_sq_sub_real_le {x : ℝ} {z : ℂ} (hz : ‖z - (x : ℂ)‖ ≤ 1 / 8) :
    ‖s8_csech z ^ 2 - (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ)‖ ≤ 12 * ‖z - (x : ℂ)‖ := by
  set h := z - (x : ℂ) with hh
  have hz' : z = (x : ℂ) + h := by rw [hh]; ring
  have hne : Complex.cosh z ≠ 0 := by rw [hz']; exact s8_cosh_ne_zero_near_real hz
  have hcx : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hc1 : s8_csech z ^ 2 = 1 - Complex.tanh z ^ 2 := by
    unfold s8_csech
    rw [Complex.tanh_eq_sinh_div_cosh, inv_pow, div_pow]
    have hcs := Complex.cosh_sq_sub_sinh_sq z
    field_simp; linear_combination -hcs
  have hc2 : (Real.cosh x)⁻¹ ^ 2 = 1 - Real.tanh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, inv_pow, div_pow]
    have hcs := Real.cosh_sq_sub_sinh_sq x
    field_simp; linear_combination -hcs
  rw [hc1, hc2, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hfac : (1 - Complex.tanh z ^ 2) - (1 - (Real.tanh x : ℂ) ^ 2) =
      -((Complex.tanh z - (Real.tanh x : ℂ)) * (Complex.tanh z + (Real.tanh x : ℂ))) := by ring
  rw [hfac, norm_neg, norm_mul]
  have hdt : ‖Complex.tanh z - (Real.tanh x : ℂ)‖ ≤ 4 * ‖h‖ := by
    rw [hz']; exact s8_norm_tanh_sub_real_le hz
  have htx : ‖(Real.tanh x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (Real.abs_tanh_lt_one x).le
  have htz : ‖Complex.tanh z‖ ≤ 2 := by
    have := norm_le_norm_sub_add (Complex.tanh z) (Real.tanh x : ℂ)
    linarith
  have hsum : ‖Complex.tanh z + (Real.tanh x : ℂ)‖ ≤ 3 :=
    (norm_add_le _ _).trans (by linarith)
  calc ‖Complex.tanh z - (Real.tanh x : ℂ)‖ * ‖Complex.tanh z + (Real.tanh x : ℂ)‖
      ≤ (4 * ‖h‖) * 3 := mul_le_mul hdt hsum (norm_nonneg _) (by positivity)
    _ = 12 * ‖h‖ := by ring

private lemma s8_norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (v : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i ∈ s, ‖v i - 1‖ ≤ ε) : ‖∏ i ∈ s, v i - 1‖ ≤ (1 + ε) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have ha' := h a (Finset.mem_insert_self a s)
    set P := ∏ i ∈ s, v i
    have hP : ‖P‖ ≤ (1 + ε) ^ s.card := by
      have : ‖P‖ ≤ ‖P - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_le_norm_sub_add P 1
      simp at this; linarith
    have e : v a * P - 1 = (v a - 1) * P + (P - 1) := by ring
    rw [e]
    calc ‖(v a - 1) * P + (P - 1)‖ ≤ ‖v a - 1‖ * ‖P‖ + ‖P - 1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ ε * (1 + ε) ^ s.card + ((1 + ε) ^ s.card - 1) := by gcongr
      _ = (1 + ε) ^ (s.card + 1) - 1 := by ring

private lemma s8_one_add_pow_sub_one_le {u : ℝ} {k : ℕ} (hu : 0 ≤ u) (huk : u * k ≤ 1) :
    (1 + u) ^ k - 1 ≤ 2 * u * k := by
  have h1 : (1 + u) ^ k ≤ Real.exp (u * k) := by
    calc (1 + u) ^ k ≤ (Real.exp u) ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) k
      _ = Real.exp (k * u) := (Real.exp_natCast_mul k u).symm
      _ = Real.exp (u * k) := by rw [mul_comm]
  have h2 : Real.exp (u * k) - 1 ≤ 2 * (u * k) := by
    have hcx := Complex.norm_exp_sub_one_le (x := ((u * k : ℝ) : ℂ)) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact huk)
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ u * k)] at hcx
    exact (le_abs_self _).trans hcx
  linarith

/-- Explicit complex angle neighborhood radius for (C5) contraction. -/
private def s8_delta (d : ℕ) : ℝ := 1 / (6400 * ((d : ℝ) + 1) ^ 2)

/-- Explicit vacancy tolerance passed to `ZFStmt d`. -/
private def s8_eps (d : ℕ) : ℝ :=
  min (1 / (2 * (1 + lamc d))) ((s8_delta d / 2) ^ 2 / (2 * (1 + lamc d) ^ 2))

private lemma s8_delta_pos (d : ℕ) : 0 < s8_delta d := by
  unfold s8_delta; positivity

private lemma s8_delta_le (d : ℕ) : s8_delta d ≤ 1 / 8 := by
  unfold s8_delta
  have hd : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have h1 : (8 : ℝ) ≤ 6400 * ((d : ℝ) + 1) ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) h1

private lemma s8_eps_pos {d : ℕ} (hd : 2 ≤ d) : 0 < s8_eps d := by
  have hlc := lamc_pos hd
  have hδ := s8_delta_pos d
  unfold s8_eps
  exact lt_min (by positivity) (by positivity)

/-- Vacancy proximity implies `cAng` proximity and the exact inverse identity `csech²(cAng w) = w`. -/
private lemma s8_cAng_near_real {d : ℕ} (hd : 2 ≤ d) {w : ℂ} {w₀ : ℝ}
    (hw0 : 1 / (1 + lamc d) ≤ w₀) (hw1 : w₀ ≤ 1) (heps : ‖w - (w₀ : ℂ)‖ ≤ s8_eps d) :
    w ≠ 0 ∧ 1 / (2 * (1 + lamc d)) ≤ w.re ∧ ‖w‖ ≤ 2 ∧
      s8_csech (s8_cAng w) ^ 2 = w ∧ ‖s8_cAng w - (am_ang w₀ : ℂ)‖ ≤ s8_delta d := by
  have hlc := lamc_pos hd
  have h1l : 0 < 1 + lamc d := by linarith
  have hw0p : 0 < w₀ := lt_of_lt_of_le (by positivity) hw0
  have he1 : ‖w - (w₀ : ℂ)‖ ≤ 1 / (2 * (1 + lamc d)) := heps.trans (min_le_left _ _)
  have he2 : ‖w - (w₀ : ℂ)‖ ≤ (s8_delta d / 2) ^ 2 / (2 * (1 + lamc d) ^ 2) :=
    heps.trans (min_le_right _ _)
  have hwre : 1 / (2 * (1 + lamc d)) ≤ w.re := by
    have hre := Complex.abs_re_le_norm (w - (w₀ : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hre
    have hhalf : 1 / (1 + lamc d) - 1 / (2 * (1 + lamc d)) = 1 / (2 * (1 + lamc d)) := by
      field_simp; ring
    linarith
  have hwnorm_ge : 1 / (2 * (1 + lamc d)) ≤ ‖w‖ :=
    hwre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w))
  have hwnorm_pos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hwnorm_ge
  have hwne : w ≠ 0 := norm_pos_iff.1 hwnorm_pos
  have hwnorm_le : ‖w‖ ≤ 2 := by
    have hle := norm_le_norm_sub_add w (w₀ : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0p] at hle
    have : 1 / (2 * (1 + lamc d)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  set r := 1 / w - 1 with hr
  set r₀ := 1 / w₀ - 1 with hr₀
  have hr₀_nn : 0 ≤ r₀ := by rw [hr₀, sub_nonneg, le_div_iff₀ hw0p]; linarith
  have hrdiff : ‖r - (r₀ : ℂ)‖ ≤ 2 * (1 + lamc d) ^ 2 * ‖w - (w₀ : ℂ)‖ := by
    have heq : r - (r₀ : ℂ) = ((w₀ : ℂ) - w) / (w * (w₀ : ℂ)) := by
      rw [hr, hr₀]; push_cast
      have hw0ne : (w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw0p.ne'
      field_simp; ring
    rw [heq, norm_div, norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hw0p]
    have hden : 1 / (2 * (1 + lamc d) ^ 2) ≤ ‖w‖ * w₀ := by
      calc 1 / (2 * (1 + lamc d) ^ 2) = 1 / (2 * (1 + lamc d)) * (1 / (1 + lamc d)) := by
            field_simp
        _ ≤ ‖w‖ * w₀ := mul_le_mul hwnorm_ge hw0 (by positivity) (by positivity)
    rw [div_le_iff₀ (mul_pos hwnorm_pos hw0p)]
    have hmul : 1 ≤ 2 * (1 + lamc d) ^ 2 * (‖w‖ * w₀) := by
      have := mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 2 * (1 + lamc d) ^ 2)
      field_simp at this ⊢; linarith
    calc ‖w - (w₀ : ℂ)‖ = 1 * ‖w - (w₀ : ℂ)‖ := (one_mul _).symm
      _ ≤ (2 * (1 + lamc d) ^ 2 * (‖w‖ * w₀)) * ‖w - (w₀ : ℂ)‖ :=
          mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
      _ = 2 * (1 + lamc d) ^ 2 * ‖w - (w₀ : ℂ)‖ * (‖w‖ * w₀) := by ring
  have hrdiff2 : ‖r - (r₀ : ℂ)‖ ≤ (s8_delta d / 2) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left he2 (by positivity : (0 : ℝ) ≤ 2 * (1 + lamc d) ^ 2)
    have : 2 * (1 + lamc d) ^ 2 * ((s8_delta d / 2) ^ 2 / (2 * (1 + lamc d) ^ 2)) =
        (s8_delta d / 2) ^ 2 := by field_simp
    linarith
  have hs_close : ‖s8_csqrt r - (Real.sqrt r₀ : ℂ)‖ ≤ s8_delta d / 2 := by
    calc ‖s8_csqrt r - (Real.sqrt r₀ : ℂ)‖ ≤ Real.sqrt ‖r - (r₀ : ℂ)‖ :=
          s8_norm_csqrt_sub_sqrt_le r hr₀_nn
      _ ≤ Real.sqrt ((s8_delta d / 2) ^ 2) := Real.sqrt_le_sqrt hrdiff2
      _ = s8_delta d / 2 := Real.sqrt_sq (by have := s8_delta_pos d; linarith)
  have hsim : |(s8_csqrt r).im| ≤ 1 / 4 := by
    have him := Complex.abs_im_le_norm (s8_csqrt r - (Real.sqrt r₀ : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
    linarith [s8_delta_le d]
  have hsre := s8_csqrt_re_nonneg r
  have hsq_re : 0 < (s8_csqrt r ^ 2 + 1).re := by
    have : (s8_csqrt r ^ 2 + 1).re = (s8_csqrt r).re ^ 2 - (s8_csqrt r).im ^ 2 + 1 := by simp [sq]
    rw [this]
    have : (s8_csqrt r).im ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (s8_csqrt r).im]
    nlinarith [sq_nonneg (s8_csqrt r).re]
  have h1 : s8_csqrt r ^ 2 + 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hsq_re)
  have h2 : s8_csqrt r + s8_csqrt1 (s8_csqrt r) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (by rw [Complex.add_re]; linarith [s8_re_csqrt1_pos h1]))
  refine ⟨hwne, hwre, hwnorm_le, ?_, ?_⟩
  · unfold s8_csech s8_cAng
    rw [inv_pow, s8_cosh_casinh_sq h1 h2, s8_csqrt_sq, hr]
    field_simp; ring
  · rw [← s8_cAng_ofReal hw0p hw1]
    unfold s8_cAng
    have heq : (1 : ℂ) / (w₀ : ℂ) - 1 = (r₀ : ℂ) := by rw [hr₀]; push_cast; rfl
    rw [heq, s8_csqrt_ofReal hr₀_nn]
    exact (s8_casinh_lip_re_nonneg (Real.sqrt_nonneg _) hsre hsim).trans (by linarith)

/-! ## 2. Complex (C5) row contraction and root Lipschitz bound -/

private lemma s8_hasDerivAt_prod_csech {k : ℕ} (x : Fin k → ℝ) (Δ : Fin k → ℂ) {z : ℂ}
    (hcosh : ∀ i : Fin k, Complex.cosh ((x i : ℂ) + z * Δ i) ≠ 0) :
    HasDerivAt (fun u : ℂ => ∏ i : Fin k, s8_csech ((x i : ℂ) + u * Δ i))
      ((∏ i : Fin k, s8_csech ((x i : ℂ) + z * Δ i)) *
        (-∑ i : Fin k, Complex.tanh ((x i : ℂ) + z * Δ i) * Δ i)) z := by
  classical
  have key : ∀ s : Finset (Fin k),
      HasDerivAt (fun u : ℂ => ∏ i ∈ s, s8_csech ((x i : ℂ) + u * Δ i))
        ((∏ i ∈ s, s8_csech ((x i : ℂ) + z * Δ i)) *
          (-∑ i ∈ s, Complex.tanh ((x i : ℂ) + z * Δ i) * Δ i)) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hasDerivAt_const]
    | insert a s ha ih =>
      have hlin : HasDerivAt (fun u : ℂ => (x a : ℂ) + u * Δ a) (Δ a) z := by
        simpa using ((hasDerivAt_id z).mul_const (Δ a)).const_add (x a : ℂ)
      have hch : HasDerivAt (fun u : ℂ => Complex.cosh ((x a : ℂ) + u * Δ a))
          (Complex.sinh ((x a : ℂ) + z * Δ a) * Δ a) z :=
        (Complex.hasDerivAt_cosh _).comp z hlin
      have hsec : HasDerivAt (fun u : ℂ => s8_csech ((x a : ℂ) + u * Δ a))
          (s8_csech ((x a : ℂ) + z * Δ a) * (-Complex.tanh ((x a : ℂ) + z * Δ a) * Δ a)) z :=
        (hch.inv (hcosh a)).congr_deriv (by
          unfold s8_csech
          rw [Complex.tanh_eq_sinh_div_cosh]
          have hne := hcosh a
          field_simp)
      have hfeq : (fun u : ℂ => ∏ i ∈ insert a s, s8_csech ((x i : ℂ) + u * Δ i)) =
          fun u : ℂ => s8_csech ((x a : ℂ) + u * Δ a) *
            ∏ i ∈ s, s8_csech ((x i : ℂ) + u * Δ i) := by
        funext u; exact Finset.prod_insert ha
      rw [hfeq]
      exact (hsec.fun_mul ih).congr_deriv (by
        rw [Finset.prod_insert ha, Finset.sum_insert ha]; ring)
  exact key Finset.univ

/-- Decomposing `∏ csech (x_i + h_i) = (∏ sech x_i) · Q` with `‖Q - 1‖ ≤ 16 k δ`. -/
private lemma s8_prod_csech_near_real {k : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ8 : δ ≤ 1 / 8)
    (hδk : 8 * δ * k ≤ 1) (x : Fin k → ℝ) (h : Fin k → ℂ) (hh : ∀ i, ‖h i‖ ≤ δ) :
    ∃ Q : ℂ, ‖Q - 1‖ ≤ 16 * δ * k ∧
      ∏ i : Fin k, s8_csech ((x i : ℂ) + h i) =
        ((∏ i : Fin k, (Real.cosh (x i))⁻¹ : ℝ) : ℂ) * Q := by
  refine ⟨∏ i : Fin k, (s8_csech ((x i : ℂ) + h i) * Complex.cosh (x i : ℂ)), ?_, ?_⟩
  · have h1 := s8_norm_prod_sub_one_le Finset.univ
      (fun i : Fin k => s8_csech ((x i : ℂ) + h i) * Complex.cosh (x i : ℂ))
      (ε := 8 * δ) (by linarith) fun i _ =>
        (s8_inv_cosh_ratio_sub_one ((hh i).trans hδ8)).trans (by linarith [hh i])
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := s8_one_add_pow_sub_one_le (by linarith : 0 ≤ 8 * δ) hδk
    linarith
  · rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hcx : (Real.cosh (x i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.cosh_pos _).ne'
    rw [Complex.ofReal_inv, ← Complex.ofReal_cosh]
    field_simp

/-- Line derivative of `s8_angFc` along `t ↦ x + t Δ` (`t ∈ [0, 1]`). -/
private lemma s8_hasDerivAt_angFc_line {k : ℕ} {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 ≤ δ)
    (hδ8 : δ ≤ 1 / 8) (hδk : 16 * δ * k < 1) (x : Fin k → ℝ) (Δ : Fin k → ℂ)
    (hΔ : ∀ i, ‖Δ i‖ ≤ δ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let w : Fin k → ℂ := fun i => (x i : ℂ) + (t : ℂ) * Δ i
    let S : ℂ := (Real.sqrt lam : ℂ) * ∏ i, s8_csech (w i)
    0 < S.re ∧
    HasDerivAt (fun r : ℝ => s8_angFc lam (fun i => (x i : ℂ) + (r : ℂ) * Δ i))
      (-(S / s8_csqrt1 S) * ∑ i, Complex.tanh (w i) * Δ i) t := by
  intro w S
  have htΔ : ∀ i, ‖(t : ℂ) * Δ i‖ ≤ δ := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    nlinarith [hΔ i, norm_nonneg (Δ i)]
  have hcosh : ∀ i, Complex.cosh (w i) ≠ 0 := fun i =>
    s8_cosh_ne_zero_near_real ((htΔ i).trans hδ8)
  obtain ⟨Q, hQ, hprod⟩ := s8_prod_csech_near_real hδ0 hδ8 (by linarith) x (fun i => (t : ℂ) * Δ i) htΔ
  have hP0 : 0 < ∏ i : Fin k, (Real.cosh (x i))⁻¹ :=
    Finset.prod_pos fun i _ => inv_pos.2 (Real.cosh_pos _)
  have hSre : 0 < S.re := by
    have hSeq : S = ((Real.sqrt lam * ∏ i : Fin k, (Real.cosh (x i))⁻¹ : ℝ) : ℂ) * Q := by
      simp only [S, w, hprod, Complex.ofReal_mul]; ring
    rw [hSeq, Complex.re_ofReal_mul]
    refine mul_pos (mul_pos (Real.sqrt_pos.2 hlam) hP0) ?_
    have hre := Complex.abs_re_le_norm (Q - 1)
    rw [Complex.sub_re, Complex.one_re, abs_le] at hre
    linarith
  have h1 : S ^ 2 + 1 ∈ Complex.slitPlane := s8_sq_add_one_mem_slitPlane_of_re_pos hSre
  have h2 : S + s8_csqrt1 S ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (by rw [Complex.add_re]; linarith [s8_re_csqrt1_pos h1]))
  refine ⟨hSre, ?_⟩
  have hPder := s8_hasDerivAt_prod_csech x Δ hcosh
  have hSder := hPder.const_mul (Real.sqrt lam : ℂ)
  have hcomp := ((s8_hasDerivAt_casinh h1 h2).comp (t : ℂ) hSder).comp_ofReal
  exact hcomp.congr_deriv (by simp only [S, w]; ring)

/-- Uniform bound on `‖S / csqrt1 S‖²` when `S = √u · Q` (`u ≥ 0`, `‖Q - 1‖ ≤ ρ < 1/3`). -/
private lemma s8_norm_S_div_csqrt1_sq {u ρ : ℝ} (hu : 0 ≤ u) (hρ0 : 0 ≤ ρ) (hρ : 3 * ρ < 1)
    {Q : ℂ} (hQ : ‖Q - 1‖ ≤ ρ) {S : ℂ} (hS : S = (Real.sqrt u : ℂ) * Q)
    (h1 : S ^ 2 + 1 ∈ Complex.slitPlane) :
    ‖S / s8_csqrt1 S‖ ^ 2 ≤ ((1 + ρ) ^ 2 / (1 - 3 * ρ)) * (u / (1 + u)) := by
  have hQnorm : ‖Q‖ ≤ 1 + ρ := by
    have := norm_le_norm_sub_add Q 1; rw [norm_one] at this; linarith
  have hQ2 : ‖Q ^ 2 - 1‖ ≤ 3 * ρ := by
    have he : Q ^ 2 - 1 = (Q - 1) * (Q + 1) := by ring
    rw [he, norm_mul]
    have hQp : ‖Q + 1‖ ≤ 2 + ρ := by
      have := norm_add_le Q 1; rw [norm_one] at this; linarith
    have : (2 + ρ) ≤ 3 := by linarith
    calc ‖Q - 1‖ * ‖Q + 1‖ ≤ ρ * (2 + ρ) := mul_le_mul hQ hQp (norm_nonneg _) hρ0
      _ ≤ 3 * ρ := by nlinarith
  have hS2 : S ^ 2 = (u : ℂ) * Q ^ 2 := by
    rw [hS, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hu]
  have hden_re : (1 - 3 * ρ) * (1 + u) ≤ (S ^ 2 + 1).re := by
    have he : S ^ 2 + 1 = ((1 + u : ℝ) : ℂ) + (u : ℂ) * (Q ^ 2 - 1) := by
      rw [hS2]; push_cast; ring
    rw [he, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    have hre := Complex.abs_re_le_norm (Q ^ 2 - 1)
    rw [abs_le] at hre
    nlinarith
  have hden : (1 - 3 * ρ) * (1 + u) ≤ ‖S ^ 2 + 1‖ :=
    hden_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hden_pos : 0 < (1 - 3 * ρ) * (1 + u) := mul_pos (by linarith) (by linarith)
  have hqsq : ‖s8_csqrt1 S‖ ^ 2 = ‖S ^ 2 + 1‖ := by rw [← norm_pow, s8_csqrt1_sq h1]
  have hnum : ‖S‖ ^ 2 ≤ u * (1 + ρ) ^ 2 := by
    rw [hS, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg u),
      Real.sq_sqrt hu]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg Q) hQnorm 2) hu
  rw [norm_div, div_pow, hqsq]
  calc ‖S‖ ^ 2 / ‖S ^ 2 + 1‖ ≤ (u * (1 + ρ) ^ 2) / ((1 - 3 * ρ) * (1 + u)) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = ((1 + ρ) ^ 2 / (1 - 3 * ρ)) * (u / (1 + u)) := by field_simp

/-- **Complex (C5) RMS contraction**: within `s8_delta d` of any real `x : Fin d → ℝ`,
`‖angFc lam z - angF lam x‖² ≤ ((1 + 1/20) / d) ∑ ‖z_i - x_i‖²` for `0 ≤ lam ≤ lamc d`. -/
private lemma s8_angFc_rms {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d)
    (x : Fin d → ℝ) (z : Fin d → ℂ) (hz : ∀ i, ‖z i - (x i : ℂ)‖ ≤ s8_delta d) :
    ‖s8_angFc lam z - (CriticalCounting.angF lam x : ℂ)‖ ^ 2 ≤
      ((1 + 1 / 20 : ℝ) / d) * ∑ i : Fin d, ‖z i - (x i : ℂ)‖ ^ 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  rcases hl0.eq_or_lt with rfl | hlam
  · rw [s8_angFc_zero]
    have h0 : CriticalCounting.angF 0 x = 0 := by simp [CriticalCounting.angF]
    rw [h0, Complex.ofReal_zero, sub_self, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  set δ := s8_delta d with hδ
  have hδ0 : 0 < δ := s8_delta_pos d
  have hδ8 : δ ≤ 1 / 8 := s8_delta_le d
  set ρ := 16 * δ * (d : ℝ) with hρ
  have hρ_le : ρ ≤ 1 / 400 := by
    rw [hρ, hδ, s8_delta]
    have h1 : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith only [hd2]
    have h2 : 16 * (1 / (6400 * ((d : ℝ) + 1) ^ 2)) * (d : ℝ) =
        (d : ℝ) / (400 * ((d : ℝ) + 1) ^ 2) := by field_simp; ring
    rw [h2, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [h1]
  have hδk : 16 * δ * (d : ℝ) < 1 := by linarith only [hρ, hρ_le]
  set Δ : Fin d → ℂ := fun i => z i - (x i : ℂ) with hΔ
  set B : ℝ := ∑ i : Fin d, ‖Δ i‖ ^ 2 with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  set M : ℝ := Real.sqrt (((1 + 1 / 20 : ℝ) / d) * B) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  set g : ℝ → ℂ := fun r => s8_angFc lam (fun i => (x i : ℂ) + (r : ℂ) * Δ i) with hg
  -- real gradient bound at x from CriticalCounting.grad_bound
  set P₀ := ∏ i : Fin d, (Real.cosh (x i))⁻¹ with hP₀
  set u := lam * P₀ ^ 2 with hu
  have hu0 : 0 ≤ u := mul_nonneg hlam.le (sq_nonneg _)
  have hgrad_u : (u / (1 + u)) * ∑ i : Fin d, Real.tanh (x i) ^ 2 ≤ 1 / (d : ℝ) := by
    have hgb : (d : ℝ) * (lamc d * P₀ ^ 2 * ∑ i : Fin d, Real.tanh (x i) ^ 2) ≤
        1 + lamc d * P₀ ^ 2 := CriticalCounting.grad_bound hd x
    set u₀ := lamc d * P₀ ^ 2 with hu₀
    have huu₀ : u ≤ u₀ := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    have hrat : u / (1 + u) ≤ u₀ / (1 + u₀) := by
      rw [div_le_div_iff₀ (by linarith only [hu0]) (by linarith only [hu0, huu₀])]
      nlinarith only [hu0, huu₀]
    have hT0 : 0 ≤ ∑ i : Fin d, Real.tanh (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hgb' : (u₀ / (1 + u₀)) * ∑ i : Fin d, Real.tanh (x i) ^ 2 ≤ 1 / (d : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith only [hu0, huu₀]) hdpos, one_mul]
      linarith only [hgb]
    exact (mul_le_mul_of_nonneg_right hrat hT0).trans hgb'
  -- numeric factor bound
  have hfac_le : ((1 + ρ) ^ 2 / (1 - 3 * ρ)) * (1 + (d : ℝ) ^ 2 * (8 * δ + 16 * δ ^ 2)) ≤
      1 + 1 / 20 := by
    have hρ0 : 0 ≤ ρ := by positivity
    have h1 : (1 + ρ) ^ 2 / (1 - 3 * ρ) ≤ 102 / 100 := by
      rw [div_le_div_iff₀ (by linarith only [hρ_le]) (by norm_num)]
      nlinarith only [hρ0, hρ_le]
    have h2 : (d : ℝ) ^ 2 * (8 * δ + 16 * δ ^ 2) ≤ 1 / 100 := by
      have hδ2 : δ ^ 2 ≤ δ := by nlinarith only [hδ0, hδ8]
      have h3 : (d : ℝ) ^ 2 * (8 * δ + 16 * δ ^ 2) ≤ (d : ℝ) ^ 2 * (24 * δ) := by
        nlinarith only [hδ2, sq_nonneg (d : ℝ)]
      have h4 : (d : ℝ) ^ 2 * (24 * δ) ≤ 24 / 6400 := by
        rw [hδ, s8_delta]
        have hd_sq : (d : ℝ) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith only [hdpos]
        rw [show (d : ℝ) ^ 2 * (24 * (1 / (6400 * ((d : ℝ) + 1) ^ 2))) =
            24 * (d : ℝ) ^ 2 / (6400 * ((d : ℝ) + 1) ^ 2) by ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hd_sq]
      linarith only [h3, h4]
    have h2' : 1 + (d : ℝ) ^ 2 * (8 * δ + 16 * δ ^ 2) ≤ 101 / 100 := by linarith only [h2]
    have hmul := mul_le_mul h1 h2' (by positivity) (by norm_num)
    linarith only [hmul]
  -- derivative bound on [0, 1]
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let w : Fin d → ℂ := fun i => (x i : ℂ) + (t : ℂ) * Δ i
      let S : ℂ := (Real.sqrt lam : ℂ) * ∏ i, s8_csech (w i)
      HasDerivWithinAt g (-(S / s8_csqrt1 S) * ∑ i, Complex.tanh (w i) * Δ i)
        (Set.Icc (0 : ℝ) 1) t := fun t ht =>
    (s8_hasDerivAt_angFc_line hlam hδ0.le hδ8 hδk x Δ hz ht.1 ht.2).2.hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let w : Fin d → ℂ := fun i => (x i : ℂ) + (t : ℂ) * Δ i
      let S : ℂ := (Real.sqrt lam : ℂ) * ∏ i, s8_csech (w i)
      ‖-(S / s8_csqrt1 S) * ∑ i, Complex.tanh (w i) * Δ i‖ ≤ M := by
    intro t ht w S
    have hSre := (s8_hasDerivAt_angFc_line hlam hδ0.le hδ8 hδk x Δ hz ht.1 ht.2).1
    have h1 : S ^ 2 + 1 ∈ Complex.slitPlane := s8_sq_add_one_mem_slitPlane_of_re_pos hSre
    have htΔ : ∀ i, ‖(t : ℂ) * Δ i‖ ≤ δ := fun i => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 (hz i) (norm_nonneg _) zero_le_one).trans (one_mul _).le
    obtain ⟨Q, hQ, hprod⟩ := s8_prod_csech_near_real hδ0.le hδ8
      (by linarith only [hδ0, hdpos, hδk, mul_pos hδ0 hdpos]) x
      (fun i => (t : ℂ) * Δ i) htΔ
    have hSeq : S = (Real.sqrt u : ℂ) * Q := by
      have hP0_nn : 0 ≤ P₀ := Finset.prod_nonneg fun i _ => (inv_pos.2 (Real.cosh_pos _)).le
      have hsu : Real.sqrt u = Real.sqrt lam * P₀ := by
        rw [hu, Real.sqrt_mul hlam.le, Real.sqrt_sq hP0_nn]
      rw [hsu, Complex.ofReal_mul]
      simp only [S, w, hprod, hP₀]; ring
    have hSbd := s8_norm_S_div_csqrt1_sq hu0 (by positivity : 0 ≤ ρ)
      (by linarith only [hρ_le]) hQ hSeq h1
    have htanh_sq : ∑ i : Fin d, ‖Complex.tanh (w i)‖ ^ 2 ≤
        (∑ i : Fin d, Real.tanh (x i) ^ 2) + (d : ℝ) * (8 * δ + 16 * δ ^ 2) := by
      have hpt : ∀ i : Fin d, ‖Complex.tanh (w i)‖ ^ 2 ≤
          Real.tanh (x i) ^ 2 + (8 * δ + 16 * δ ^ 2) := by
        intro i
        have hdt := s8_norm_tanh_sub_real_le (x := x i) ((htΔ i).trans hδ8)
        have hle : ‖Complex.tanh (w i)‖ ≤ |Real.tanh (x i)| + 4 * δ := by
          have htr := norm_le_norm_sub_add (Complex.tanh (w i)) (Real.tanh (x i) : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs] at htr
          linarith only [htr, hdt, htΔ i]
        have habs : |Real.tanh (x i)| ≤ 1 := (Real.abs_tanh_lt_one _).le
        have hsq : ‖Complex.tanh (w i)‖ ^ 2 ≤ (|Real.tanh (x i)| + 4 * δ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [show (|Real.tanh (x i)| + 4 * δ) ^ 2 =
            |Real.tanh (x i)| ^ 2 + 8 * δ * |Real.tanh (x i)| + 16 * δ ^ 2 by ring,
          sq_abs] at hsq
        nlinarith only [hsq, habs, hδ0]
      calc ∑ i : Fin d, ‖Complex.tanh (w i)‖ ^ 2
          ≤ ∑ i : Fin d, (Real.tanh (x i) ^ 2 + (8 * δ + 16 * δ ^ 2)) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = (∑ i : Fin d, Real.tanh (x i) ^ 2) + (d : ℝ) * (8 * δ + 16 * δ ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    have hCS : ‖∑ i : Fin d, Complex.tanh (w i) * Δ i‖ ^ 2 ≤
        (∑ i : Fin d, ‖Complex.tanh (w i)‖ ^ 2) * B := by
      have htri : ‖∑ i : Fin d, Complex.tanh (w i) * Δ i‖ ≤
          ∑ i : Fin d, ‖Complex.tanh (w i)‖ * ‖Δ i‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_mul])
      calc ‖∑ i : Fin d, Complex.tanh (w i) * Δ i‖ ^ 2
          ≤ (∑ i : Fin d, ‖Complex.tanh (w i)‖ * ‖Δ i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ i : Fin d, ‖Complex.tanh (w i)‖ ^ 2) * B :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hu1 : u / (1 + u) ≤ 1 := by
      rw [div_le_one (by linarith only [hu0])]; linarith only [hu0]
    have hprod_bd : ‖-(S / s8_csqrt1 S) * ∑ i, Complex.tanh (w i) * Δ i‖ ^ 2 ≤
        ((1 + 1 / 20 : ℝ) / d) * B := by
      rw [norm_mul, norm_neg, mul_pow]
      have htot : (u / (1 + u)) * ((∑ i : Fin d, Real.tanh (x i) ^ 2) +
          (d : ℝ) * (8 * δ + 16 * δ ^ 2)) ≤
          (1 / (d : ℝ)) * (1 + (d : ℝ) ^ 2 * (8 * δ + 16 * δ ^ 2)) := by
        have hstep : (u / (1 + u)) * ((d : ℝ) * (8 * δ + 16 * δ ^ 2)) ≤
            (d : ℝ) * (8 * δ + 16 * δ ^ 2) :=
          (mul_le_mul_of_nonneg_right hu1 (by positivity)).trans (one_mul _).le
        have heq : 1 / (d : ℝ) + (d : ℝ) * (8 * δ + 16 * δ ^ 2) =
            (1 / (d : ℝ)) * (1 + (d : ℝ) ^ 2 * (8 * δ + 16 * δ ^ 2)) := by field_simp
        rw [mul_add, ← heq]
        exact add_le_add hgrad_u hstep
      have hrat_nn : 0 ≤ (1 + ρ) ^ 2 / (1 - 3 * ρ) :=
        div_nonneg (sq_nonneg _) (by linarith only [hρ_le])
      have hS_step : ‖S / s8_csqrt1 S‖ ^ 2 * ‖∑ i, Complex.tanh (w i) * Δ i‖ ^ 2 ≤
          (((1 + ρ) ^ 2 / (1 - 3 * ρ)) * (u / (1 + u))) *
            (((∑ i : Fin d, Real.tanh (x i) ^ 2) + (d : ℝ) * (8 * δ + 16 * δ ^ 2)) * B) :=
        mul_le_mul hSbd (hCS.trans (mul_le_mul_of_nonneg_right htanh_sq hB0))
          (sq_nonneg _) (mul_nonneg hrat_nn (div_nonneg hu0 (by linarith only [hu0])))
      have hmid : ((1 + ρ) ^ 2 / (1 - 3 * ρ)) *
          ((u / (1 + u)) * ((∑ i : Fin d, Real.tanh (x i) ^ 2) +
            (d : ℝ) * (8 * δ + 16 * δ ^ 2))) ≤
          ((1 + 1 / 20 : ℝ) / (d : ℝ)) := by
        calc ((1 + ρ) ^ 2 / (1 - 3 * ρ)) *
              ((u / (1 + u)) * ((∑ i : Fin d, Real.tanh (x i) ^ 2) +
                (d : ℝ) * (8 * δ + 16 * δ ^ 2)))
            ≤ ((1 + ρ) ^ 2 / (1 - 3 * ρ)) *
              ((1 / (d : ℝ)) * (1 + (d : ℝ) ^ 2 * (8 * δ + 16 * δ ^ 2))) :=
              mul_le_mul_of_nonneg_left htot hrat_nn
          _ = (((1 + ρ) ^ 2 / (1 - 3 * ρ)) * (1 + (d : ℝ) ^ 2 * (8 * δ + 16 * δ ^ 2))) / (d : ℝ) := by
              ring
          _ ≤ (1 + 1 / 20 : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right hfac_le hdpos.le
      calc ‖S / s8_csqrt1 S‖ ^ 2 * ‖∑ i, Complex.tanh (w i) * Δ i‖ ^ 2
          ≤ ((1 + ρ) ^ 2 / (1 - 3 * ρ)) *
              ((u / (1 + u)) * ((∑ i : Fin d, Real.tanh (x i) ^ 2) +
                (d : ℝ) * (8 * δ + 16 * δ ^ 2))) * B := hS_step.trans (le_of_eq (by ring))
        _ ≤ ((1 + 1 / 20 : ℝ) / d) * B := mul_le_mul_of_nonneg_right hmid hB0
    rw [hM, Real.le_sqrt (norm_nonneg _) (mul_nonneg (by positivity) hB0)]
    exact hprod_bd
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have hg1 : g 1 = s8_angFc lam z := by
    simp only [hg, hΔ, Complex.ofReal_one, one_mul]; congr 1; funext i; ring
  have hg0 : g 0 = (CriticalCounting.angF lam x : ℂ) := by
    simp only [hg, Complex.ofReal_zero, zero_mul, add_zero, s8_angFc_ofReal]
  rw [hg1, hg0, sub_zero, norm_one, mul_one] at hmvt
  calc ‖s8_angFc lam z - (CriticalCounting.angF lam x : ℂ)‖ ^ 2
      ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmvt 2
    _ = ((1 + 1 / 20 : ℝ) / d) * B := Real.sq_sqrt (by positivity)

/-- **Complex root-row Lipschitz bound** (for `k ≤ d + 1` slots). -/
private lemma s8_angFc_root_lip {d k : ℕ} (hd : 2 ≤ d) (hk : k ≤ d + 1) {lam : ℝ}
    (hl0 : 0 ≤ lam) (x : Fin k → ℝ) (z : Fin k → ℂ)
    (hz : ∀ i, ‖z i - (x i : ℂ)‖ ≤ s8_delta d) :
    ‖s8_angFc lam z - (CriticalCounting.angF lam x : ℂ)‖ ≤
      4 * ∑ i : Fin k, ‖z i - (x i : ℂ)‖ := by
  rcases hl0.eq_or_lt with rfl | hlam
  · rw [s8_angFc_zero]
    have h0 : CriticalCounting.angF 0 x = 0 := by simp [CriticalCounting.angF]
    rw [h0, Complex.ofReal_zero, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => norm_nonneg _)
  set δ := s8_delta d with hδ
  have hδ0 : 0 < δ := s8_delta_pos d
  have hδ8 : δ ≤ 1 / 8 := s8_delta_le d
  set ρ := 16 * δ * (k : ℝ) with hρ
  have hk' : (k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hk
  have hρ_le : ρ ≤ 1 / 100 := by
    rw [hρ, hδ, s8_delta]
    have h1 : (k : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : 16 * (1 / (6400 * ((d : ℝ) + 1) ^ 2)) * (k : ℝ) =
        (k : ℝ) / (400 * ((d : ℝ) + 1) ^ 2) := by field_simp; ring
    rw [h2, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hδk : 16 * δ * (k : ℝ) < 1 := by linarith
  set Δ : Fin k → ℂ := fun i => z i - (x i : ℂ) with hΔ
  set g : ℝ → ℂ := fun r => s8_angFc lam (fun i => (x i : ℂ) + (r : ℂ) * Δ i) with hg
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let w : Fin k → ℂ := fun i => (x i : ℂ) + (t : ℂ) * Δ i
      let S : ℂ := (Real.sqrt lam : ℂ) * ∏ i, s8_csech (w i)
      HasDerivWithinAt g (-(S / s8_csqrt1 S) * ∑ i, Complex.tanh (w i) * Δ i)
        (Set.Icc (0 : ℝ) 1) t := fun t ht =>
    (s8_hasDerivAt_angFc_line hlam hδ0.le hδ8 hδk x Δ hz ht.1 ht.2).2.hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let w : Fin k → ℂ := fun i => (x i : ℂ) + (t : ℂ) * Δ i
      let S : ℂ := (Real.sqrt lam : ℂ) * ∏ i, s8_csech (w i)
      ‖-(S / s8_csqrt1 S) * ∑ i, Complex.tanh (w i) * Δ i‖ ≤ 4 * ∑ i : Fin k, ‖Δ i‖ := by
    intro t ht w S
    have hSre := (s8_hasDerivAt_angFc_line hlam hδ0.le hδ8 hδk x Δ hz ht.1 ht.2).1
    have h1 : S ^ 2 + 1 ∈ Complex.slitPlane := s8_sq_add_one_mem_slitPlane_of_re_pos hSre
    have htΔ : ∀ i, ‖(t : ℂ) * Δ i‖ ≤ δ := fun i => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [hz i, norm_nonneg (Δ i), ht.2]
    obtain ⟨Q, hQ, hprod⟩ := s8_prod_csech_near_real hδ0.le hδ8 (by linarith) x
      (fun i => (t : ℂ) * Δ i) htΔ
    set P₀ := ∏ i : Fin k, (Real.cosh (x i))⁻¹
    set u := lam * P₀ ^ 2
    have hu0 : 0 ≤ u := mul_nonneg hlam.le (sq_nonneg _)
    have hSeq : S = (Real.sqrt u : ℂ) * Q := by
      have hP0_nn : 0 ≤ P₀ := Finset.prod_nonneg fun i _ => (inv_pos.2 (Real.cosh_pos _)).le
      have hsu : Real.sqrt u = Real.sqrt lam * P₀ := by
        rw [Real.sqrt_mul hlam.le, Real.sqrt_sq hP0_nn]
      rw [hsu, Complex.ofReal_mul]
      simp only [S, w, hprod, P₀]; ring
    have hSbd := s8_norm_S_div_csqrt1_sq hu0 (by positivity : 0 ≤ ρ) (by linarith) hQ hSeq h1
    have hu1 : u / (1 + u) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hS2 : ‖S / s8_csqrt1 S‖ ≤ 2 := by
      have hsq : ‖S / s8_csqrt1 S‖ ^ 2 ≤ 4 := by
        have hrat : (1 + ρ) ^ 2 / (1 - 3 * ρ) ≤ 4 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [show 0 ≤ ρ by positivity]
        calc ‖S / s8_csqrt1 S‖ ^ 2 ≤ ((1 + ρ) ^ 2 / (1 - 3 * ρ)) * (u / (1 + u)) := hSbd
          _ ≤ 4 * 1 := mul_le_mul hrat hu1 (by positivity) (by norm_num)
          _ = 4 := mul_one _
      nlinarith [norm_nonneg (S / s8_csqrt1 S)]
    have htanh_le : ∀ i, ‖Complex.tanh (w i)‖ ≤ 2 := fun i => by
      have hdt := s8_norm_tanh_sub_real_le (x := x i) ((htΔ i).trans hδ8)
      have hle := norm_le_norm_sub_add (Complex.tanh (w i)) (Real.tanh (x i) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at hle
      have := (Real.abs_tanh_lt_one (x i)).le
      linarith [htΔ i]
    have hsum : ‖∑ i : Fin k, Complex.tanh (w i) * Δ i‖ ≤ 2 * ∑ i : Fin k, ‖Δ i‖ := by
      calc ‖∑ i : Fin k, Complex.tanh (w i) * Δ i‖
          ≤ ∑ i : Fin k, ‖Complex.tanh (w i) * Δ i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin k, 2 * ‖Δ i‖ := Finset.sum_le_sum fun i _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (htanh_le i) (norm_nonneg _)
        _ = 2 * ∑ i : Fin k, ‖Δ i‖ := (Finset.mul_sum _ _ _).symm
    rw [norm_mul, norm_neg]
    calc ‖S / s8_csqrt1 S‖ * ‖∑ i, Complex.tanh (w i) * Δ i‖
        ≤ 2 * (2 * ∑ i : Fin k, ‖Δ i‖) :=
          mul_le_mul hS2 hsum (norm_nonneg _) (by norm_num)
      _ = 4 * ∑ i : Fin k, ‖Δ i‖ := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have hg1 : g 1 = s8_angFc lam z := by
    simp only [hg, hΔ, Complex.ofReal_one, one_mul]; congr 1; funext i; ring
  have hg0 : g 0 = (CriticalCounting.angF lam x : ℂ) := by
    simp only [hg, Complex.ofReal_zero, zero_mul, add_zero, s8_angFc_ofReal]
  simpa [hg1, hg0] using hmvt

/-! ## 3. Real/complex activity bridges and complex ordered recursion -/

private def s8_actR {V : Type*} [DecidableEq V] (d : ℕ) (b₀ : V → ℝ) (Ch : Finset V)
    (x : V → ℝ) (v : V) : ℝ :=
  if v ∈ Ch then rootAct d (x v) else b₀ v

private lemma s8_rootActC_ofReal (d : ℕ) (r : ℝ) :
    rootActC d (r : ℂ) = (rootAct d r : ℂ) := by
  unfold rootActC rootAct
  push_cast; rfl

private lemma s8_actC_cl_eq {V : Type*} [DecidableEq V] (d : ℕ) (b₀ : V → ℝ) (Ch : Finset V)
    (x : V → ℝ) : actC d b₀ Ch (cl x) = fun v => (s8_actR d b₀ Ch x v : ℂ) := by
  funext v
  unfold actC s8_actR cl
  split_ifs with hv
  · exact s8_rootActC_ofReal d (x v)
  · rfl

private lemma s8_actR_bounds {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {b₀ : V → ℝ} (hb₀ : ∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d) {Ch : Finset V} {x : V → ℝ}
    (hx : ∀ i ∈ Ch, 0 ≤ x i ∧ x i ≤ 1) (v : V) :
    0 ≤ s8_actR d b₀ Ch x v ∧ s8_actR d b₀ Ch x v ≤ lamc d := by
  unfold s8_actR
  split_ifs with hv
  · obtain ⟨h0, h1⟩ := hx v hv
    have hlc := lamc_pos hd
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hden : 1 ≤ 1 + x v / ((d : ℝ) - 1) := by
      have : 0 ≤ x v / ((d : ℝ) - 1) := div_nonneg h0 hd1.le
      linarith
    unfold rootAct
    refine ⟨div_nonneg (mul_nonneg hlc.le (by linarith)) (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · exact hb₀ v

private lemma s8_Zf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (R : Finset V) :
    SCGen.Zf H (fun v => (b v : ℂ)) R = ((SCGen.Zf H b R : ℝ) : ℂ) := by
  unfold SCGen.Zf
  push_cast; rfl

private lemma s8_vacf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (R : Finset V) (v : V) :
    SCGen.vacf H (fun u => (b u : ℂ)) R v = ((SCGen.vacf H b R v : ℝ) : ℂ) := by
  unfold SCGen.vacf
  rw [s8_Zf_ofReal, s8_Zf_ofReal, Complex.ofReal_div]

private lemma s8_occf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (R : Finset V) (v : V) :
    SCGen.occf H (fun u => (b u : ℂ)) R v = ((SCGen.occf H b R v : ℝ) : ℂ) := by
  unfold SCGen.occf
  rw [s8_Zf_ofReal]
  push_cast; rfl

private lemma s8_varf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (R : Finset V) (v : V) :
    SCGen.varf H (fun u => (b u : ℂ)) R v = ((SCGen.varf H b R v : ℝ) : ℂ) := by
  unfold SCGen.varf
  rw [s8_occf_ofReal]
  push_cast; rfl

private lemma s8_prod_fin_pad_C {α : Type*} (g : α → ℂ) (L : List α) {k : ℕ} (hk : L.length ≤ k) :
    ∏ i : Fin k, ((L[(i : ℕ)]?).map g).getD 1 = (L.map g).prod := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ,
      List.map_cons, List.prod_cons]
    rw [ih (by simp at hk; omega)]
    rfl

/-- Complex ordered recursion at an unchanged vertex `u ∉ Ch` with at most `k ≤ d + 1` slots. -/
private lemma s8_cAng_rec {V : Type*} [DecidableEq V] {d k : ℕ} (hd : 2 ≤ d) (hk : k ≤ d + 1)
    {H : SimpleGraph V} [DecidableRel H.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) {b₀ : V → ℝ} (hb₀ : ∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d)
    {Ch T : Finset V} {x : V → ℝ} {y : V → ℂ}
    (hZ : ∀ R ⊆ T, SCGen.Zf H (actC d b₀ Ch y) R ≠ 0)
    (hnear : ∀ R ⊆ T, ∀ z ∈ R,
      s8_csech (s8_cAng (SCGen.vacf H (actC d b₀ Ch y) R z)) ^ 2 =
          SCGen.vacf H (actC d b₀ Ch y) R z ∧
        ‖s8_cAng (SCGen.vacf H (actC d b₀ Ch y) R z) -
          (am_ang (SCGen.vacf H (s8_actR d b₀ Ch x) R z) : ℂ)‖ ≤ s8_delta d)
    {P : Finset V} {u : V} (hPT : P ⊆ T) (huP : u ∈ P) (huCh : u ∉ Ch)
    (hlen : (ord P u).length ≤ k) :
    s8_cAng (SCGen.vacf H (actC d b₀ Ch y) P u) =
      s8_angFc (b₀ u) (fun i : Fin k =>
        match (SCGen.kids (P.erase u) (ord P u))[(i : ℕ)]? with
        | some q => s8_cAng (SCGen.vacf H (actC d b₀ Ch y) q.1 q.2)
        | none => 0) := by
  set L := SCGen.kids (P.erase u) (ord P u) with hL
  set zc : Fin k → ℂ := fun i =>
    match L[(i : ℕ)]? with
    | some q => s8_cAng (SCGen.vacf H (actC d b₀ Ch y) q.1 q.2)
    | none => 0 with hzc
  set rx : Fin k → ℝ := fun i =>
    match L[(i : ℕ)]? with
    | some q => am_ang (SCGen.vacf H (s8_actR d b₀ Ch x) q.1 q.2)
    | none => 0 with hrx
  have hkid_props : ∀ q ∈ L, q.2 ∈ q.1 ∧ q.1 ⊆ T := by
    intro q hq
    obtain ⟨hsub, _⟩ := SCGen.mem_kids hq
    have hroot := SCGen.kids_root_mem (fun z hz => by
      have := ((hord P u).2 z).1 hz
      exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord P u).1 hq
    exact ⟨hroot, hsub.trans ((erase_subset u P).trans hPT)⟩
  have hzc_sq : ∀ i : Fin k, s8_csech (zc i) ^ 2 =
      ((L[(i : ℕ)]?).map (fun q => SCGen.vacf H (actC d b₀ Ch y) q.1 q.2)).getD 1 := by
    intro i
    simp only [hzc]
    cases hget : L[(i : ℕ)]? with
    | none => simp [s8_csech]
    | some q =>
      have hq := hkid_props q (List.mem_of_getElem? hget)
      simpa using (hnear q.1 hq.2 q.2 hq.1).1
  have hprod_sq : (∏ i : Fin k, s8_csech (zc i)) ^ 2 =
      (L.map (fun q => SCGen.vacf H (actC d b₀ Ch y) q.1 q.2)).prod := by
    rw [← Finset.prod_pow]
    simp_rw [hzc_sq]
    exact s8_prod_fin_pad_C _ L (by rw [hL, SCGen.length_kids]; exact hlen)
  have hrec := SCGen.op_rec (actC d b₀ Ch y) huP (ord P u) (SCGen.sdiff_ord_eq_delN hord P u)
    (fun R hR => hZ R (hR.trans hPT))
  have hbu : actC d b₀ Ch y u = (b₀ u : ℂ) := by unfold actC; rw [if_neg huCh]
  rw [hbu, ← hL, ← hprod_sq] at hrec
  have hsub : 1 / SCGen.vacf H (actC d b₀ Ch y) P u - 1 =
      ((Real.sqrt (b₀ u) : ℂ) * ∏ i : Fin k, s8_csech (zc i)) ^ 2 := by
    rw [hrec, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (hb₀ u).1]; ring
  unfold s8_cAng s8_angFc
  congr 1
  rcases (hb₀ u).1.eq_or_lt with hb0 | hbpos
  · rw [← hb0] at hsub ⊢
    simp only [Real.sqrt_zero, Complex.ofReal_zero, zero_mul, zero_pow two_ne_zero] at hsub ⊢
    rw [hsub]; simp [s8_csqrt]
  · refine s8_csqrt_eq_of_sq_re_pos hsub.symm ?_
    have hclose : ∀ i : Fin k, ‖zc i - (rx i : ℂ)‖ ≤ s8_delta d := by
      intro i
      simp only [hzc, hrx]
      cases hget : L[(i : ℕ)]? with
      | none => simp [(s8_delta_pos d).le]
      | some q =>
        have hq := hkid_props q (List.mem_of_getElem? hget)
        exact (hnear q.1 hq.2 q.2 hq.1).2
    have hδ0 := (s8_delta_pos d).le
    have hδ8 := s8_delta_le d
    have hk' : (k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hk
    have hδk : 16 * s8_delta d * (k : ℝ) < 1 := by
      unfold s8_delta
      have h1 : (k : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
      rw [show 16 * (1 / (6400 * ((d : ℝ) + 1) ^ 2)) * (k : ℝ) =
          (k : ℝ) / (400 * ((d : ℝ) + 1) ^ 2) by field_simp; ring, div_lt_one (by positivity)]
      nlinarith
    obtain ⟨Q, hQ, hprod⟩ := s8_prod_csech_near_real hδ0 hδ8 (by linarith) rx
      (fun i => zc i - (rx i : ℂ)) hclose
    have hprod' : ∏ i : Fin k, s8_csech (zc i) =
        ((∏ i : Fin k, (Real.cosh (rx i))⁻¹ : ℝ) : ℂ) * Q := by
      rw [← hprod]
      exact Finset.prod_congr rfl fun i _ => by congr 1; ring
    rw [hprod', ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    have hP0 : 0 < ∏ i : Fin k, (Real.cosh (rx i))⁻¹ :=
      Finset.prod_pos fun i _ => inv_pos.2 (Real.cosh_pos _)
    refine mul_pos (mul_pos (Real.sqrt_pos.2 hbpos) hP0) ?_
    have hre := Complex.abs_re_le_norm (Q - 1)
    rw [Complex.sub_re, Complex.one_re, abs_le] at hre
    linarith

/-! ## 4. Stopping set of first hits of `Ch` and path injection into `Walks.greenLen` -/

private def s8_wordsUpTo (d N : ℕ) : Finset (List (Fin d)) :=
  (Finset.range (N + 1)).biUnion fun l =>
    (Finset.univ : Finset (Fin l → Fin d)).image List.ofFn

private lemma s8_mem_wordsUpTo {d N : ℕ} {γ : List (Fin d)} :
    γ ∈ s8_wordsUpTo d N ↔ γ.length ≤ N := by
  unfold s8_wordsUpTo
  simp only [mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, f, rfl⟩
    simp only [List.length_ofFn]; omega
  · intro hlen
    exact ⟨γ.length, by omega, fun i => γ[i.1], by simp⟩

private def s8_hitCh {V : Type*} [DecidableEq V] (d : ℕ) (ord : Finset V → V → List V)
    (p₀ : Finset V × V) (Ch : Finset V) (γ : List (Fin d)) : Prop :=
  ∃ q, SCGen.opState ord p₀ γ = some q ∧ q.2 ∈ Ch

open Classical in
private def s8_firstHit {V : Type*} [DecidableEq V] (d : ℕ) (ord : Finset V → V → List V)
    (p₀ : Finset V × V) (Ch : Finset V) (N : ℕ) : Finset (List (Fin d)) :=
  (s8_wordsUpTo d N).filter fun γ =>
    s8_hitCh d ord p₀ Ch γ ∧ ∀ τ, τ <+: γ → τ ≠ γ → ¬ s8_hitCh d ord p₀ Ch τ

private lemma s8_firstHit_prefixFree {V : Type*} [DecidableEq V] (d : ℕ)
    (ord : Finset V → V → List V) (p₀ : Finset V × V) (Ch : Finset V) (N : ℕ) :
    SCAng.PrefixFree (s8_firstHit d ord p₀ Ch N) := by
  intro a ha b hb hab
  classical
  simp only [s8_firstHit, mem_filter] at ha hb
  by_contra hne
  exact hb.2.2 a hab hne ha.2.1

private lemma s8_firstHit_len_le {V : Type*} [DecidableEq V] (d : ℕ)
    (ord : Finset V → V → List V) (p₀ : Finset V × V) (Ch : Finset V) (N : ℕ)
    {σ : List (Fin d)} (hσ : σ ∈ s8_firstHit d ord p₀ Ch N) : σ.length ≤ N := by
  classical
  simp only [s8_firstHit, mem_filter] at hσ
  exact s8_mem_wordsUpTo.1 hσ.1

private lemma s8_opState_card_add_length {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (γ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 →
      SCGen.opState ord p γ = some q → q.1.card + γ.length ≤ p.1.card := by
  intro γ
  induction γ with
  | nil =>
    intro p q _ h
    simp only [SCGen.opState, Option.some.injEq] at h
    subst h; simp
  | cons k γ ih =>
    intro p q hp h
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem := List.mem_of_getElem? hk
      have hsub := (SCGen.mem_kids hmem).1
      have hp' := SCGen.kids_root_mem (fun x hx => by
        have := ((hord p.1 p.2).2 x).1 hx
        exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord p.1 p.2).1 hmem
      have h1 := ih p' q hp' h
      have h2 : p'.1.card ≤ (p.1.erase p.2).card := card_le_card hsub
      rw [card_erase_of_mem hp] at h2
      have hpos : 1 ≤ p.1.card := card_pos.2 ⟨p.2, hp⟩
      simp only [List.length_cons]
      omega

private lemma s8_opState_none_of_card_le {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ}
    {p : Finset V × V} (hp : p.2 ∈ p.1) {γ : List (Fin d)} (hlen : p.1.card ≤ γ.length) :
    SCGen.opState ord p γ = none := by
  cases h : SCGen.opState ord p γ with
  | none => rfl
  | some q =>
    obtain ⟨hq, -⟩ := SCGen.opState_inv hord γ p q hp h
    have h1 := s8_opState_card_add_length hord γ p q hp h
    have hqpos : 1 ≤ q.1.card := card_pos.2 ⟨q.2, hq⟩
    omega

private lemma s8_not_hitCh_of_no_prefix {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ}
    {p₀ : Finset V × V} (hp₀ : p₀.2 ∈ p₀.1) (Ch : Finset V) {γ : List (Fin d)}
    (hno : ∀ σ ∈ s8_firstHit d ord p₀ Ch p₀.1.card, ¬ σ <+: γ) :
    ¬ s8_hitCh d ord p₀ Ch γ := by
  classical
  intro hhit
  have hex : ∃ k : ℕ, s8_hitCh d ord p₀ Ch (γ.take k) := ⟨γ.length, by simpa using hhit⟩
  set k := Nat.find hex with hk_def
  have hk_hit : s8_hitCh d ord p₀ Ch (γ.take k) := Nat.find_spec hex
  have hk_le : k ≤ γ.length := Nat.find_min' hex (by simpa using hhit)
  have hlen_lt : (γ.take k).length ≤ p₀.1.card := by
    obtain ⟨q, hq, -⟩ := hk_hit
    have h1 := s8_opState_card_add_length hord (γ.take k) p₀ q hp₀ hq
    omega
  have hmem : γ.take k ∈ s8_firstHit d ord p₀ Ch p₀.1.card := by
    simp only [s8_firstHit, mem_filter]
    refine ⟨s8_mem_wordsUpTo.2 hlen_lt, hk_hit, ?_⟩
    intro τ hτp hτne hτhit
    have hτtake : τ = γ.take τ.length := by
      have h1 : τ <+: γ := hτp.trans (List.take_prefix k γ)
      obtain ⟨r, hr⟩ := h1
      rw [← hr, List.take_left]
    have hlt : τ.length < k := by
      have hle1 : τ.length ≤ (γ.take k).length := hτp.length_le
      have hlen_tk : (γ.take k).length = k := List.length_take_of_le hk_le
      by_contra hge
      have heq_len : τ.length = k := by omega
      apply hτne
      rw [hτtake, heq_len]
    exact Nat.find_min hex hlt (hτtake ▸ hτhit)
  exact hno (γ.take k) hmem (List.take_prefix k γ)

private lemma s8_kids_getElem?_snd {V : Type*} [DecidableEq V] :
    ∀ (R : Finset V) (L : List V) (k : ℕ),
      ((SCGen.kids R L)[k]?).map Prod.snd = L[k]? := by
  intro R L
  induction L generalizing R with
  | nil => intro k; simp [SCGen.kids]
  | cons u L ih =>
    intro k
    cases k with
    | zero => simp [SCGen.kids]
    | succ k => simpa [SCGen.kids] using ih (R.erase u) k

-- Vertex trace along an ordered-deletion word (equals the walk support).
private def s8_opTrace {V : Type*} [DecidableEq V] {d : ℕ} (ord : Finset V → V → List V) :
    Finset V × V → List (Fin d) → List V
  | p, [] => [p.2]
  | p, k :: γ =>
      match (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
      | some p' => p.2 :: s8_opTrace ord p' γ
      | none => [p.2]

private lemma s8_opState_to_path_trace {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {T : Finset V} {d : ℕ} :
    ∀ (γ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 → p.1 ⊆ T →
      SCGen.opState ord p γ = some q →
      ∃ w : (SCClkRows.restr H T).Walk p.2 q.2,
        w.IsPath ∧ w.length = γ.length ∧ w.support = s8_opTrace ord p γ ∧
        ∀ z ∈ w.support, z ∈ p.1 := by
  intro γ
  induction γ with
  | nil =>
    intro p q hp _ h
    simp only [SCGen.opState, Option.some.injEq] at h
    subst h
    exact ⟨Walk.nil, Walk.IsPath.nil, rfl, rfl, fun z hz => by
      simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hp⟩
  | cons k γ ih =>
    intro p q hp hpT h
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem := List.mem_of_getElem? hk
      obtain ⟨hsub, hpr⟩ := SCGen.mem_kids hmem
      have hp' := SCGen.kids_root_mem (fun x hx => by
        have := ((hord p.1 p.2).2 x).1 hx
        exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord p.1 p.2).1 hmem
      have hadjH : H.Adj p.2 p'.2 := (((hord p.1 p.2).2 p'.2).1 hpr).2.2
      have hp'T : p'.1 ⊆ T := hsub.trans ((erase_subset p.2 p.1).trans hpT)
      have hadjR : (SCClkRows.restr H T).Adj p.2 p'.2 := ⟨hadjH, hpT hp, hp'T hp'⟩
      obtain ⟨w', hw'p, hw'l, hw'tr, hw's⟩ := ih p' q hp' hp'T h
      refine ⟨Walk.cons hadjR w', ?_, by simp [hw'l], ?_, ?_⟩
      · rw [Walk.cons_isPath_iff]
        refine ⟨hw'p, fun hmem' => (mem_erase.1 (hsub (hw's p.2 hmem'))).1 rfl⟩
      · simp [Walk.support_cons, s8_opTrace, hk, hw'tr]
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hp
        · exact (erase_subset p.2 p.1) (hsub (hw's z hz))

private lemma s8_opTrace_head {V : Type*} [DecidableEq V] {d : ℕ}
    (ord : Finset V → V → List V) (p : Finset V × V) (γ : List (Fin d)) :
    (s8_opTrace ord p γ).head? = some p.2 := by
  cases γ with
  | nil => rfl
  | cons k γ =>
    simp only [s8_opTrace]
    cases (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? <;> rfl

private lemma s8_opTrace_inj {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (γ₁ γ₂ : List (Fin d)) (p q₁ q₂ : Finset V × V),
      SCGen.opState ord p γ₁ = some q₁ → SCGen.opState ord p γ₂ = some q₂ →
      s8_opTrace ord p γ₁ = s8_opTrace ord p γ₂ → γ₁ = γ₂ := by
  intro γ₁
  induction γ₁ with
  | nil =>
    intro γ₂ p q₁ q₂ _ h₂ htr
    cases γ₂ with
    | nil => rfl
    | cons k₂ γ₂ =>
      simp only [SCGen.opState] at h₂
      cases hk₂ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₂ : ℕ)]? with
      | none => rw [hk₂] at h₂; simp at h₂
      | some p₂' =>
        simp only [s8_opTrace, hk₂, List.cons.injEq] at htr
        have hne : s8_opTrace ord p₂' γ₂ ≠ [] := by
          intro he; have := s8_opTrace_head ord p₂' γ₂; rw [he] at this; simp at this
        exact absurd htr.2.symm hne
  | cons k₁ γ₁ ih =>
    intro γ₂ p q₁ q₂ h₁ h₂ htr
    cases γ₂ with
    | nil =>
      simp only [SCGen.opState] at h₁
      cases hk₁ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₁ : ℕ)]? with
      | none => rw [hk₁] at h₁; simp at h₁
      | some p₁' =>
        simp only [s8_opTrace, hk₁, List.cons.injEq] at htr
        have hne : s8_opTrace ord p₁' γ₁ ≠ [] := by
          intro he; have := s8_opTrace_head ord p₁' γ₁; rw [he] at this; simp at this
        exact absurd htr.2 hne
    | cons k₂ γ₂ =>
      simp only [SCGen.opState] at h₁ h₂
      cases hk₁ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₁ : ℕ)]? with
      | none => rw [hk₁] at h₁; simp at h₁
      | some p₁' =>
        cases hk₂ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₂ : ℕ)]? with
        | none => rw [hk₂] at h₂; simp at h₂
        | some p₂' =>
          rw [hk₁] at h₁; rw [hk₂] at h₂
          simp only [s8_opTrace, hk₁, hk₂, List.cons.injEq] at htr
          have hhead : p₁'.2 = p₂'.2 := by
            have := congrArg List.head? htr.2
            rw [s8_opTrace_head, s8_opTrace_head] at this
            exact Option.some.inj this
          have hget₁ : (ord p.1 p.2)[(k₁ : ℕ)]? = some p₁'.2 := by
            rw [← s8_kids_getElem?_snd (p.1.erase p.2), hk₁]; rfl
          have hget₂ : (ord p.1 p.2)[(k₂ : ℕ)]? = some p₂'.2 := by
            rw [← s8_kids_getElem?_snd (p.1.erase p.2), hk₂]; rfl
          rw [hhead] at hget₁
          have hveq : (ord p.1 p.2)[(k₁ : ℕ)]'(List.getElem?_eq_some_iff.1 hget₁).1 =
              (ord p.1 p.2)[(k₂ : ℕ)]'(List.getElem?_eq_some_iff.1 hget₂).1 :=
            (List.getElem?_eq_some_iff.1 hget₁).2.trans (List.getElem?_eq_some_iff.1 hget₂).2.symm
          have hkeq : k₁ = k₂ := Fin.ext ((List.Nodup.getElem_inj_iff (hord p.1 p.2).1).1 hveq)
          subst hkeq
          have hp'eq : p₁' = p₂' := Option.some.inj (hk₁.symm.trans hk₂)
          subst hp'eq
          congr 1
          exact ih γ₂ p₁' q₁ q₂ h₁ h₂ htr.2

private lemma s8_rate_le {d : ℕ} (hd : 2 ≤ d) :
    (1 + 1 / 20 : ℝ) * (d : ℝ) ^ (-(3 / 10 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 5 : ℝ)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have h10 : (1 + 1 / 20 : ℝ) ≤ (d : ℝ) ^ (1 / 10 : ℝ) := by
    have hpow : (1 + 1 / 20 : ℝ) ^ (10 : ℕ) ≤ (d : ℝ) := by
      have : (1 + 1 / 20 : ℝ) ^ (10 : ℕ) ≤ 2 := by norm_num
      linarith
    calc (1 + 1 / 20 : ℝ) = ((1 + 1 / 20 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (d : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  calc (1 + 1 / 20 : ℝ) * (d : ℝ) ^ (-(3 / 10 : ℝ))
      ≤ (d : ℝ) ^ (1 / 10 : ℝ) * (d : ℝ) ^ (-(3 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_right h10 (Real.rpow_nonneg hdpos.le _)
    _ = (d : ℝ) ^ ((1 / 10 : ℝ) + -(3 / 10 : ℝ)) := (Real.rpow_add hdpos _ _).symm
    _ = (d : ℝ) ^ (-(1 / 5 : ℝ)) := by congr 1; norm_num

private lemma s8_rpow_neg_fifth_lt_one {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) ^ (-(1 / 5 : ℝ)) < 1 := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  exact Real.rpow_lt_one_of_one_lt_of_neg hd1 (by norm_num)

private lemma s8_support_mapLe {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {u v : V} (w : G₁.Walk u v) : (w.mapLe hle).support = w.support := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [Walk.mapLe, Walk.support_cons, ih]

/-- **Stopped-mass exponential decay** from `RPCStmt d` and `PathFar`:
`∑_{σ ∈ S} ((1 + 1/20) / d)^|σ| ≤ (C_rpc / (1 - d^{-1/5})) · (d^{-1/5})^{m₀}`. -/
private lemma s8_stopped_mass_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Ch T R₀ : Finset V}
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (hChX : Ch ⊆ X) (hR₀T : R₀ ⊆ T) {v₀ : V} (hv₀ : v₀ ∈ R₀)
    {C_rpc : ℝ} (hCrpc0 : 0 ≤ C_rpc)
    (hRPC : ∀ l : ℕ, ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v₀ i ≤
      C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l)
    {m₀ : ℕ} (hfar : PathFar H R₀ v₀ Ch m₀) :
    ∑ σ ∈ s8_firstHit d ord (R₀, v₀) Ch R₀.card,
        ((1 + 1 / 20 : ℝ) / d) ^ σ.length ≤
      C_rpc / (1 - (d : ℝ) ^ (-(1 / 5 : ℝ))) * ((d : ℝ) ^ (-(1 / 5 : ℝ))) ^ m₀ := by
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hdpos.le
  set S := s8_firstHit d ord (R₀, v₀) Ch R₀.card with hS
  -- every σ ∈ S has length ≥ m₀ and hits some j ∈ Ch ⊆ X
  have hσ_mem : ∀ σ ∈ S, ∃ q, SCGen.opState ord (R₀, v₀) σ = some q ∧ q.2 ∈ Ch ∧
      m₀ ≤ σ.length := by
    intro σ hσ
    simp only [hS, s8_firstHit, mem_filter] at hσ
    obtain ⟨q, hq, hqCh⟩ := hσ.2.1
    obtain ⟨w, hwp, hwl, -, hws⟩ := s8_opState_to_path_trace hord σ (R₀, v₀) q hv₀ hR₀T hq
    let wH : H.Walk v₀ q.2 := w.mapLe (SCClkRows.restr_le H T)
    have hsuppH : wH.support = w.support := s8_support_mapLe (SCClkRows.restr_le H T) w
    have hwHp : wH.IsPath := by
      rw [Walk.isPath_def] at hwp ⊢
      rw [hsuppH]; exact hwp
    have hwHs : ∀ z ∈ wH.support, z ∈ R₀ := fun z hz => hws z (hsuppH ▸ hz)
    have hml := hfar q.2 hqCh wH hwHp hwHs
    simp only [wH, Walk.length_mapLe, hwl] at hml
    exact ⟨q, hq, hqCh, hml⟩
  -- for each fixed length l, bound the d^{-l}-weighted count by ∑_{j ∈ X} greenLen
  have hlev : ∀ l : ℕ,
      ∑ σ ∈ S.filter (fun σ => σ.length = l), ((d : ℝ)⁻¹) ^ l ≤
        ∑ j ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v₀ j := by
    intro l
    set Sl := S.filter (fun σ => σ.length = l) with hSl
    let endV : List (Fin d) → V := fun σ =>
      match SCGen.opState ord (R₀, v₀) σ with
      | some q => q.2
      | none => v₀
    have hmaps : ∀ σ ∈ Sl, endV σ ∈ X := by
      intro σ hσ
      obtain ⟨q, hq, hqCh, -⟩ := hσ_mem σ (mem_filter.1 hσ).1
      simp only [endV, hq]
      exact hChX hqCh
    rw [← Finset.sum_fiberwise_of_maps_to (t := X) (g := endV) hmaps]
    refine Finset.sum_le_sum fun j _ => ?_
    set Slj := Sl.filter (fun σ => endV σ = j)
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold Walks.greenLen
    have hgreen_eq : ∑ p ∈ (univ : Finset ((SCClkRows.restr H T).Path v₀ j)).filter
        (fun p => p.1.length = l), ((d : ℝ)⁻¹) ^ p.1.length =
        (((univ : Finset ((SCClkRows.restr H T).Path v₀ j)).filter
          (fun p => p.1.length = l)).card : ℝ) * ((d : ℝ)⁻¹) ^ l := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hgreen_eq]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hdi0 l)
    norm_cast
    -- inject Slj into paths of length l from v₀ to j
    have hex_path : ∀ σ ∈ Slj, ∃ p : (SCClkRows.restr H T).Path v₀ j,
        p.1.length = l ∧ p.1.support = s8_opTrace ord (R₀, v₀) σ := by
      intro σ hσ
      have hσSl := (mem_filter.1 hσ).1
      have hend := (mem_filter.1 hσ).2
      have hσS := (mem_filter.1 hσSl).1
      have hlen := (mem_filter.1 hσSl).2
      obtain ⟨q, hq, -, -⟩ := hσ_mem σ hσS
      have hqj : q.2 = j := by simpa [endV, hq] using hend
      obtain ⟨w, hwp, hwl, hwtr, -⟩ := s8_opState_to_path_trace hord σ (R₀, v₀) q hv₀ hR₀T hq
      subst hqj
      exact ⟨⟨w, hwp⟩, hwl.trans hlen, hwtr⟩
    have hcard_le : Slj.card ≤
        ((univ : Finset ((SCClkRows.restr H T).Path v₀ j)).filter (fun p => p.1.length = l)).card := by
      rw [← Finset.card_attach (s := Slj)]
      refine Finset.card_le_card_of_injOn (fun σ => Classical.choose (hex_path σ.1 σ.2)) ?_ ?_
      · intro σ _
        simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
        exact (Classical.choose_spec (hex_path σ.1 σ.2)).1
      · intro σ₁ _ σ₂ _ heq
        dsimp only at heq
        apply Subtype.ext
        have htr₁ := (Classical.choose_spec (hex_path σ₁.1 σ₁.2)).2
        have htr₂ := (Classical.choose_spec (hex_path σ₂.1 σ₂.2)).2
        have hsupp : s8_opTrace ord (R₀, v₀) σ₁.1 = s8_opTrace ord (R₀, v₀) σ₂.1 := by
          rw [← htr₁, ← htr₂, heq]
        obtain ⟨q₁, hq₁, -, -⟩ := hσ_mem σ₁.1 (mem_filter.1 (mem_filter.1 σ₁.2).1).1
        obtain ⟨q₂, hq₂, -, -⟩ := hσ_mem σ₂.1 (mem_filter.1 (mem_filter.1 σ₂.2).1).1
        exact s8_opTrace_inj hord σ₁.1 σ₂.1 (R₀, v₀) q₁ q₂ hq₁ hq₂ hsupp
    exact hcard_le
  -- Group S by length in `Icc m₀ R₀.card`
  have hmaps_l : ∀ σ ∈ S, σ.length ∈ Icc m₀ R₀.card := by
    intro σ hσ
    obtain ⟨-, -, -, hml⟩ := hσ_mem σ hσ
    exact mem_Icc.2 ⟨hml, s8_firstHit_len_le d ord (R₀, v₀) Ch R₀.card hσ⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := Icc m₀ R₀.card) (g := List.length) hmaps_l]
  set r : ℝ := (d : ℝ) ^ (-(1 / 5 : ℝ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hdpos.le _
  have hr1 : r < 1 := s8_rpow_neg_fifth_lt_one hd
  have hterm : ∀ l ∈ Icc m₀ R₀.card,
      ∑ σ ∈ S.filter (fun σ => σ.length = l), ((1 + 1 / 20 : ℝ) / d) ^ σ.length ≤
        C_rpc * r ^ l := by
    intro l _
    rw [Finset.sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2]]
    have hpow : ((1 + 1 / 20 : ℝ) / d) ^ l = (1 + 1 / 20 : ℝ) ^ l * ((d : ℝ)⁻¹) ^ l := by
      rw [div_eq_mul_inv, mul_pow]
    simp_rw [hpow]
    rw [← Finset.mul_sum]
    calc (1 + 1 / 20 : ℝ) ^ l * ∑ σ ∈ S.filter (fun σ => σ.length = l), ((d : ℝ)⁻¹) ^ l
        ≤ (1 + 1 / 20 : ℝ) ^ l * ∑ j ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v₀ j :=
          mul_le_mul_of_nonneg_left (hlev l) (by positivity)
      _ ≤ (1 + 1 / 20 : ℝ) ^ l * (C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l) :=
          mul_le_mul_of_nonneg_left (hRPC l) (by positivity)
      _ = C_rpc * ((1 + 1 / 20 : ℝ) * (d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l := by rw [mul_pow]; ring
      _ ≤ C_rpc * r ^ l :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (s8_rate_le hd) l) hCrpc0
  calc ∑ l ∈ Icc m₀ R₀.card, ∑ σ ∈ S.filter (fun σ => σ.length = l),
          ((1 + 1 / 20 : ℝ) / d) ^ σ.length
      ≤ ∑ l ∈ Icc m₀ R₀.card, C_rpc * r ^ l := Finset.sum_le_sum hterm
    _ = C_rpc * ∑ l ∈ Icc m₀ R₀.card, r ^ l := (Finset.mul_sum _ _ _).symm
    _ ≤ C_rpc * (r ^ m₀ / (1 - r)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCrpc0
        -- geometric tail over Icc m₀ R₀.card
        have hsub : Icc m₀ R₀.card = (Finset.range (R₀.card + 1 - m₀)).image (fun k => m₀ + k) := by
          ext l
          simp only [mem_Icc, mem_image, mem_range]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨l - m₀, by omega, by omega⟩
          · rintro ⟨k, hk, rfl⟩; omega
        rw [hsub, Finset.sum_image (fun a _ b _ h => by omega)]
        simp_rw [pow_add]
        rw [← Finset.mul_sum, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 m₀)
        rw [← one_div, geom_sum_eq hr1.ne, ← neg_sub 1 (r ^ _), ← neg_sub 1 r, neg_div_neg_eq]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (R₀.card + 1 - m₀)]) (by linarith)
    _ = C_rpc / (1 - r) * r ^ m₀ := by ring

/-! ## 5. Vacancy exponential decay (real + complex comparison) -/

private lemma s8_child_props {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {H : SimpleGraph V} [DecidableRel H.Adj] (hdeg : ∀ v, H.degree v ≤ d + 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {R Ch : Finset V} {w : V} (hwR : w ∈ R) {m : ℕ} (hfar : PathFar H R w Ch m)
    {q : Finset V × V} (hq : q ∈ SCGen.kids (R.erase w) (ord R w)) :
    q.2 ∈ q.1 ∧ q.1 ⊆ R.erase w ∧ H.Adj w q.2 ∧ (ord q.1 q.2).length ≤ d ∧
      PathFar H q.1 q.2 Ch (m - 1) := by
  obtain ⟨hsub, hpr⟩ := SCGen.mem_kids hq
  have hroot := SCGen.kids_root_mem (fun x hx => by
    have := ((hord R w).2 x).1 hx
    exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord R w).1 hq
  have hadj : H.Adj w q.2 := (((hord R w).2 q.2).1 hpr).2.2
  have hlen : (ord q.1 q.2).length ≤ d := by
    have hwnot : w ∉ q.1 := fun h => (mem_erase.1 (hsub h)).1 rfl
    rw [← List.toFinset_card_of_nodup (hord q.1 q.2).1]
    have hs : (ord q.1 q.2).toFinset ⊆ (H.neighborFinset q.2).erase w := by
      intro x hx
      rw [List.mem_toFinset, (hord q.1 q.2).2 x] at hx
      exact mem_erase.2 ⟨fun h => hwnot (h ▸ hx.1), (H.mem_neighborFinset _ _).2 hx.2.2⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem ((H.mem_neighborFinset _ _).2 hadj.symm),
      H.card_neighborFinset_eq_degree] at hc
    have := hdeg q.2; omega
  have hfar' : PathFar H q.1 q.2 Ch (m - 1) := by
    intro j hj p hp hps
    have hwnot : w ∉ p.support := fun hm => (mem_erase.1 (hsub (hps w hm))).1 rfl
    have hcp : (Walk.cons hadj p).IsPath := (Walk.cons_isPath_iff hadj p).2 ⟨hp, hwnot⟩
    have hcs : ∀ z ∈ (Walk.cons hadj p).support, z ∈ R := by
      intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hwR
      · exact (erase_subset w R) (hsub (hps z hz))
    have hml := hfar j hj (Walk.cons hadj p) hcp hcs
    simp only [Walk.length_cons] at hml
    omega
  exact ⟨hroot, hsub, hadj, hlen, hfar'⟩

private lemma s8_root_len_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {H : SimpleGraph V} [DecidableRel H.Adj] (hdeg : ∀ v, H.degree v ≤ d + 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) (R : Finset V) (w : V) :
    (ord R w).length ≤ d + 1 := by
  rw [← List.toFinset_card_of_nodup (hord R w).1]
  have hs : (ord R w).toFinset ⊆ H.neighborFinset w := by
    intro x hx
    rw [List.mem_toFinset, (hord R w).2 x] at hx
    exact (H.mem_neighborFinset _ _).2 hx.2.2
  exact (card_le_card hs).trans (by rw [H.card_neighborFinset_eq_degree]; exact hdeg w)

private lemma s8_rpow_neg_fifth_eq_exp {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    Real.sqrt (((d : ℝ) ^ (-(1 / 5 : ℝ))) ^ m) = Real.exp (-(Real.log d / 10 * m)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hdpos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hdpos.le,
    Real.rpow_def_of_pos hdpos]
  congr 1; ring

private lemma s8_exp_pred_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Real.exp (-(c * ((m - 1 : ℕ) : ℝ))) ≤ Real.exp c * Real.exp (-(c * (m : ℝ))) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  cases m with
  | zero => simp; linarith
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_succ]
    linarith

/-- **Vacancy exponential decay** (combining real comparison via `critSSMGen_tc` and complex
comparison via `superMean_le` + complex (C5)). -/
private lemma s8_vac_decay {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Ch T : Finset V}
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hChX : Ch ⊆ X)
    {b₀ : V → ℝ} (hb₀ : ∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d)
    {u x : V → ℝ} (hu : ∀ i ∈ Ch, 0 ≤ u i ∧ u i ≤ 1) (hx : ∀ i ∈ Ch, 0 ≤ x i ∧ x i ≤ 1)
    {y : V → ℂ}
    (hZ : ∀ R ⊆ T, SCGen.Zf H (actC d b₀ Ch y) R ≠ 0)
    (hZF : ∀ R ⊆ T, ∀ z ∈ R,
      ‖SCGen.vacf H (actC d b₀ Ch y) R z - SCGen.vacf H (actC d b₀ Ch (cl x)) R z‖ ≤ s8_eps d)
    {C_rpc : ℝ} (hCrpc0 : 0 ≤ C_rpc)
    (hRPC : ∀ v : V, ∀ l : ℕ, ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v i ≤
      C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l)
    {R : Finset V} (hRT : R ⊆ T) {w : V} (hwR : w ∈ R) {m : ℕ} (hfar : PathFar H R w Ch m) :
    ‖SCGen.vacf H (actC d b₀ Ch y) R w - SCGen.vacf H (actC d b₀ Ch (cl u)) R w‖ ≤
      max 3 ((2 * am_A0 d + 48 * s8_delta d) * ((d : ℝ) + 1) *
        Real.sqrt (C_rpc / (1 - (d : ℝ) ^ (-(1 / 5 : ℝ)))) * Real.exp (Real.log d / 10)) *
        Real.exp (-(Real.log d / 10 * m)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hlc := lamc_pos hd
  have hc_pos : 0 < Real.log d / 10 := by
    have : 0 < Real.log d := Real.log_pos (by linarith)
    linarith
  set bx := s8_actR d b₀ Ch x with hbx
  set bu := s8_actR d b₀ Ch u with hbu
  have hbx_bd := s8_actR_bounds hd hb₀ hx
  have hbu_bd := s8_actR_bounds hd hb₀ hu
  have hbx0 : ∀ v, 0 ≤ bx v := fun v => (hbx_bd v).1
  have hbx1 : ∀ v, bx v ≤ lamc d := fun v => (hbx_bd v).2
  have hbu0 : ∀ v, 0 ≤ bu v := fun v => (hbu_bd v).1
  have hbu1 : ∀ v, bu v ≤ lamc d := fun v => (hbu_bd v).2
  -- proximity facts from H_zf_near for all subproblems of T
  have hnear_all : ∀ Q ⊆ T, ∀ z ∈ Q,
      SCGen.vacf H (actC d b₀ Ch y) Q z ≠ 0 ∧
      1 / (2 * (1 + lamc d)) ≤ (SCGen.vacf H (actC d b₀ Ch y) Q z).re ∧
      ‖SCGen.vacf H (actC d b₀ Ch y) Q z‖ ≤ 2 ∧
      s8_csech (s8_cAng (SCGen.vacf H (actC d b₀ Ch y) Q z)) ^ 2 =
        SCGen.vacf H (actC d b₀ Ch y) Q z ∧
      ‖s8_cAng (SCGen.vacf H (actC d b₀ Ch y) Q z) -
        (am_ang (SCGen.vacf H bx Q z) : ℂ)‖ ≤ s8_delta d := by
    intro Q hQT z hzQ
    have hvb := SCGen.vacf_bounds (G := H) hbx0 hbx1 Q z
    have hzf := hZF Q hQT z hzQ
    rw [s8_actC_cl_eq, s8_vacf_ofReal] at hzf
    exact s8_cAng_near_real hd hvb.1 hvb.2 hzf
  -- trivial case m = 0
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have h1 := (hnear_all R hRT w hwR).2.2.1
    have h2 := SCGen.vacf_bounds (G := H) hbu0 hbu1 R w
    have h3 : ‖SCGen.vacf H (actC d b₀ Ch (cl u)) R w‖ ≤ 1 := by
      rw [s8_actC_cl_eq, s8_vacf_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ((by positivity : (0 : ℝ) ≤ 1 / (1 + lamc d)).trans h2.1)]
      exact h2.2
    calc ‖SCGen.vacf H (actC d b₀ Ch y) R w - SCGen.vacf H (actC d b₀ Ch (cl u)) R w‖
        ≤ ‖SCGen.vacf H (actC d b₀ Ch y) R w‖ + ‖SCGen.vacf H (actC d b₀ Ch (cl u)) R w‖ :=
          norm_sub_le _ _
      _ ≤ 2 + 1 := add_le_add h1 h3
      _ = 3 := by norm_num
      _ ≤ _ := le_max_left _ _
  -- case m ≥ 1: w ∉ Ch
  have hwCh : w ∉ Ch := by
    intro hwC
    have h0 := hfar w hwC Walk.nil Walk.IsPath.nil (fun z hz => by
      simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hwR)
    simp at h0; omega
  let ord : Finset V → V → List V := fun S v => ((S.erase v).filter (H.Adj v)).toList
  have hord : SCGen.IsSlotOrder H ord := SCGen.isSlotOrder_canon
  set L := SCGen.kids (R.erase w) (ord R w) with hL
  have hLlen : L.length ≤ d + 1 := by
    rw [hL, SCGen.length_kids]; exact s8_root_len_le hdeg hord R w
  set Cmass := C_rpc / (1 - (d : ℝ) ^ (-(1 / 5 : ℝ))) with hCmass
  have hr1 := s8_rpow_neg_fifth_lt_one hd
  have hCmass0 : 0 ≤ Cmass := div_nonneg hCrpc0 (by linarith)
  have hdecay_eq : Real.sqrt (Cmass * ((d : ℝ) ^ (-(1 / 5 : ℝ))) ^ (m - 1)) =
      Real.sqrt Cmass * Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ))) := by
    rw [Real.sqrt_mul hCmass0, s8_rpow_neg_fifth_eq_exp hd (m - 1)]
  -- Bound on each child q ∈ L (both real and complex comparisons!)
  have hchild_real : ∀ q ∈ L,
      |am_ang (SCGen.vacf H bx q.1 q.2) - am_ang (SCGen.vacf H bu q.1 q.2)| ≤
        am_A0 d * (Real.sqrt Cmass * Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ)))) := by
    intro q hq
    obtain ⟨hq2, hqsub, -, hqlen, hqfar⟩ := s8_child_props hdeg hord hwR hfar hq
    have hqT : q.1 ⊆ T := hqsub.trans ((erase_subset w R).trans hRT)
    set N := q.1.card with hN
    set S := s8_firstHit d ord q Ch N with hS
    have hvt_x := SCGen.op_isVacTree hd hdeg bx hbx0 hbx1 hord q.1 hq2 hqlen N
    have hvt_u := SCGen.op_isVacTree hd hdeg bu hbu0 hbu1 hord q.1 hq2 hqlen N
    have hat_x := hvt_x.toAng hd
    have hat_u := hvt_u.toAng hd
    have htc := SCAng.critSSMGen_tc hd N (SCGen.opAct bx ord q.1 q.2)
      (fun γ => am_ang (SCGen.opZ H bx ord q.1 q.2 γ))
      (fun γ => am_ang (SCGen.opZ H bu ord q.1 q.2 γ))
      S (s8_firstHit_prefixFree d ord q Ch N)
      (fun σ hσ => s8_firstHit_len_le d ord q Ch N hσ)
      (fun γ hγ _ => ⟨hat_x.act_nonneg γ hγ, hat_x.act_le γ hγ⟩)
      (fun γ hγ hno => by
        refine ⟨hat_x.recur γ hγ, ?_⟩
        rw [hat_u.recur γ hγ]
        congr 1
        unfold SCGen.opAct
        cases hst : SCGen.opState ord (q.1, q.2) γ with
        | none => rfl
        | some r =>
          have hnot : r.2 ∉ Ch := fun hrC =>
            s8_not_hitCh_of_no_prefix hord hq2 Ch hno ⟨r, hst, hrC⟩
          simp [hbx, hbu, s8_actR, hnot])
      (fun γ hγ _ => by
        have hnone := s8_opState_none_of_card_le hord hq2 (by omega : q.1.card ≤ γ.length)
        unfold SCGen.opZ
        rw [show (q.1, q.2) = q from Prod.eta q, hnone])
      (B := am_A0 d) (fun σ hσ => by
        have hlen := s8_firstHit_len_le d ord q Ch N hσ
        have rx := hat_x.range σ hlen
        have ru := hat_u.range σ hlen
        rw [abs_le]; constructor <;> linarith [rx.1, rx.2, ru.1, ru.2])
    have hmass_le : ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length ≤
        Cmass * ((d : ℝ) ^ (-(1 / 5 : ℝ))) ^ (m - 1) := by
      have h1 : ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length ≤
          ∑ σ ∈ S, ((1 + 1 / 20 : ℝ) / d) ^ σ.length :=
        Finset.sum_le_sum fun σ _ => pow_le_pow_left₀ (by positivity)
          (by rw [div_eq_mul_inv]; nlinarith [inv_nonneg.2 hdpos.le]) _
      exact h1.trans (s8_stopped_mass_le hd hord hChX hqT hq2 hCrpc0 (hRPC q.2) hqfar)
    have hA0 : 0 ≤ am_A0 d := (cs_A0_pos hd).le
    calc |am_ang (SCGen.vacf H bx q.1 q.2) - am_ang (SCGen.vacf H bu q.1 q.2)|
        ≤ am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := htc
      _ ≤ am_A0 d * Real.sqrt (Cmass * ((d : ℝ) ^ (-(1 / 5 : ℝ))) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmass_le) hA0
      _ = am_A0 d * (Real.sqrt Cmass * Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ)))) := by
          rw [hdecay_eq]
  have hchild_cplx : ∀ q ∈ L,
      ‖s8_cAng (SCGen.vacf H (actC d b₀ Ch y) q.1 q.2) -
        (am_ang (SCGen.vacf H bx q.1 q.2) : ℂ)‖ ≤
        s8_delta d * (Real.sqrt Cmass * Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ)))) := by
    intro q hq
    obtain ⟨hq2, hqsub, -, hqlen, hqfar⟩ := s8_child_props hdeg hord hwR hfar hq
    have hqT : q.1 ⊆ T := hqsub.trans ((erase_subset w R).trans hRT)
    set N := q.1.card with hN
    set S := s8_firstHit d ord q Ch N with hS
    let zy : List (Fin d) → ℂ := fun γ =>
      match SCGen.opState ord q γ with
      | some r => s8_cAng (SCGen.vacf H (actC d b₀ Ch y) r.1 r.2)
      | none => 0
    let zx : List (Fin d) → ℝ := fun γ =>
      match SCGen.opState ord q γ with
      | some r => am_ang (SCGen.vacf H bx r.1 r.2)
      | none => 0
    have hzy_close : ∀ γ : List (Fin d), ‖zy γ - (zx γ : ℂ)‖ ≤ s8_delta d := by
      intro γ
      simp only [zy, zx]
      cases hst : SCGen.opState ord q γ with
      | none => simp [(s8_delta_pos d).le]
      | some r =>
        obtain ⟨hr2, hrq⟩ := SCGen.opState_inv hord γ q r hq2 hst
        exact (hnear_all r.1 (hrq.trans hqT) r.2 hr2).2.2.2.2
    have hsup := SCAng.superMean_le N (fun _ _ => (1 + 1 / 20 : ℝ) / d)
      (fun γ => ‖zy γ - (zx γ : ℂ)‖ ^ 2) S (fun _ _ => by positivity)
      (s8_firstHit_prefixFree d ord q Ch N) (fun σ hσ => s8_firstHit_len_le d ord q Ch N hσ)
      (fun γ hγ hno => by
        cases hst : SCGen.opState ord q γ with
        | none =>
          simp only [zy, zx, hst, Complex.ofReal_zero, sub_self, norm_zero, zero_pow two_ne_zero]
          exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (sq_nonneg _)
        | some r =>
          obtain ⟨hr2, hrq⟩ := SCGen.opState_inv hord γ q r hq2 hst
          have hrCh : r.2 ∉ Ch := fun hrC =>
            s8_not_hitCh_of_no_prefix hord hq2 Ch hno ⟨r, hst, hrC⟩
          have hrlen : (ord r.1 r.2).length ≤ d :=
            SCGen.opState_len_le hord hdeg q.1 q.2 hqlen γ r hst
          have hzy_rec : zy γ = s8_angFc (b₀ r.2) (fun i : Fin d => zy (γ ++ [i])) := by
            simp only [zy, hst]
            have hstep := s8_cAng_rec hd (by omega : d ≤ d + 1) hord hb₀ hZ
              (fun Q hQT z hzQ => ⟨(hnear_all Q hQT z hzQ).2.2.2.1,
                (hnear_all Q hQT z hzQ).2.2.2.2⟩)
              (hrq.trans hqT) hr2 hrCh hrlen
            rw [hstep]
            congr 1; funext i
            rw [SCGen.opState_append, hst, Option.bind_some]
            cases (SCGen.kids (r.1.erase r.2) (ord r.1 r.2))[(i : ℕ)]? <;> rfl
          have hzx_rec : zx γ = CriticalCounting.angF (b₀ r.2) (fun i : Fin d => zx (γ ++ [i])) := by
            have hvt := (SCGen.op_isVacTree hd hdeg bx hbx0 hbx1 hord q.1 hq2 hqlen N).toAng hd
            have hrec := hvt.recur γ hγ
            have hact_eq : SCGen.opAct bx ord q.1 q.2 γ = b₀ r.2 := by
              unfold SCGen.opAct
              rw [show (q.1, q.2) = q from Prod.eta q, hst]
              simp [hbx, s8_actR, hrCh]
            have hz_eq : ∀ δ : List (Fin d), am_ang (SCGen.opZ H bx ord q.1 q.2 δ) = zx δ := by
              intro δ; unfold SCGen.opZ; simp only [zx, Prod.eta]
              cases SCGen.opState ord q δ <;> simp [am_ang_one]
            rw [hz_eq γ, hact_eq] at hrec
            simpa [hz_eq] using hrec
          rw [hzy_rec, hzx_rec, ← Finset.mul_sum]
          exact s8_angFc_rms hd (hb₀ r.2).1 (hb₀ r.2).2 (fun i => zx (γ ++ [i]))
            (fun i => zy (γ ++ [i])) (fun i => hzy_close (γ ++ [i])))
      (fun γ hγ _ => by
        have hnone := s8_opState_none_of_card_le hord hq2 (by omega : q.1.card ≤ γ.length)
        simp [zy, zx, hnone])
    simp only [SCAng.pathW_const] at hsup
    have hsq : ‖zy [] - (zx [] : ℂ)‖ ^ 2 ≤
        s8_delta d ^ 2 * (Cmass * ((d : ℝ) ^ (-(1 / 5 : ℝ))) ^ (m - 1)) := by
      calc ‖zy [] - (zx [] : ℂ)‖ ^ 2
          ≤ ∑ σ ∈ S, ((1 + 1 / 20 : ℝ) / d) ^ σ.length * ‖zy σ - (zx σ : ℂ)‖ ^ 2 := hsup
        _ ≤ ∑ σ ∈ S, ((1 + 1 / 20 : ℝ) / d) ^ σ.length * s8_delta d ^ 2 :=
            Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hzy_close σ) 2) (by positivity)
        _ = s8_delta d ^ 2 * ∑ σ ∈ S, ((1 + 1 / 20 : ℝ) / d) ^ σ.length := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ s8_delta d ^ 2 * (Cmass * ((d : ℝ) ^ (-(1 / 5 : ℝ))) ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left
              (s8_stopped_mass_le hd hord hChX hqT hq2 hCrpc0 (hRPC q.2) hqfar) (sq_nonneg _)
    calc ‖s8_cAng (SCGen.vacf H (actC d b₀ Ch y) q.1 q.2) - (am_ang (SCGen.vacf H bx q.1 q.2) : ℂ)‖
        = Real.sqrt (‖zy [] - (zx [] : ℂ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (s8_delta d ^ 2 * (Cmass * ((d : ℝ) ^ (-(1 / 5 : ℝ))) ^ (m - 1))) :=
          Real.sqrt_le_sqrt hsq
      _ = s8_delta d * (Real.sqrt Cmass * Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ)))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (s8_delta_pos d).le, hdecay_eq]
  -- Combine children at the root (R, w) for Term 1 (real)
  have hterm1 : |SCGen.vacf H bx R w - SCGen.vacf H bu R w| ≤
      2 * am_A0 d * ((d : ℝ) + 1) * Real.sqrt Cmass *
        Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ))) := by
    have hZx : ∀ Q ⊆ R, SCGen.Zf H bx Q ≠ 0 := fun Q _ =>
      (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hbx0 Q)).ne'
    have hZu : ∀ Q ⊆ R, SCGen.Zf H bu Q ≠ 0 := fun Q _ =>
      (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hbu0 Q)).ne'
    have hrec_x := SCGen.op_rec bx hwR (ord R w) (SCGen.sdiff_ord_eq_delN hord R w) hZx
    have hrec_u := SCGen.op_rec bu hwR (ord R w) (SCGen.sdiff_ord_eq_delN hord R w) hZu
    rw [← hL, ← Fin.prod_univ_fun_getElem] at hrec_x hrec_u
    have hbxw : bx w = b₀ w := by simp [hbx, s8_actR, hwCh]
    have hbuw : bu w = b₀ w := by simp [hbu, s8_actR, hwCh]
    rw [hbxw] at hrec_x; rw [hbuw] at hrec_u
    have hvb_x : ∀ Q z, 0 < SCGen.vacf H bx Q z ∧ SCGen.vacf H bx Q z ≤ 1 := fun Q z => by
      have := SCGen.vacf_bounds (G := H) hbx0 hbx1 Q z
      exact ⟨lt_of_lt_of_le (by positivity) this.1, this.2⟩
    have hvb_u : ∀ Q z, 0 < SCGen.vacf H bu Q z ∧ SCGen.vacf H bu Q z ≤ 1 := fun Q z => by
      have := SCGen.vacf_bounds (G := H) hbu0 hbu1 Q z
      exact ⟨lt_of_lt_of_le (by positivity) this.1, this.2⟩
    have hang_x := SCAng.angF_ang (hb₀ w).1
      (fun j : Fin L.length => SCGen.vacf H bx (L[j.1]).1 (L[j.1]).2)
      (fun j => (hvb_x _ _).1) (fun j => (hvb_x _ _).2) hrec_x
    have hang_u := SCAng.angF_ang (hb₀ w).1
      (fun j : Fin L.length => SCGen.vacf H bu (L[j.1]).1 (L[j.1]).2)
      (fun j => (hvb_u _ _).1) (fun j => (hvb_u _ _).2) hrec_u
    have hrlip := SCAng.root_lip (hb₀ w).1
      (fun j : Fin L.length => am_ang (SCGen.vacf H bx (L[j.1]).1 (L[j.1]).2))
      (fun j : Fin L.length => am_ang (SCGen.vacf H bu (L[j.1]).1 (L[j.1]).2))
    rw [hang_x, hang_u] at hrlip
    have hang_bd : |am_ang (SCGen.vacf H bx R w) - am_ang (SCGen.vacf H bu R w)| ≤
        ((d : ℝ) + 1) * (am_A0 d * (Real.sqrt Cmass *
          Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ))))) := by
      refine hrlip.trans ?_
      calc ∑ j : Fin L.length, |am_ang (SCGen.vacf H bx (L[j.1]).1 (L[j.1]).2) -
              am_ang (SCGen.vacf H bu (L[j.1]).1 (L[j.1]).2)|
          ≤ ∑ _j : Fin L.length, am_A0 d * (Real.sqrt Cmass *
              Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ)))) :=
            Finset.sum_le_sum fun j _ => hchild_real L[j.1] (List.getElem_mem _)
        _ = (L.length : ℝ) * (am_A0 d * (Real.sqrt Cmass *
              Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ))))) := by simp
        _ ≤ ((d : ℝ) + 1) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hLlen)
            (mul_nonneg (cs_A0_pos hd).le (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
    have e1 := cs_v_eq (hvb_x R w).1 (hvb_x R w).2
    have e2 := cs_v_eq (hvb_u R w).1 (hvb_u R w).2
    have hlip := cs_tanh_sq_lip (am_ang (SCGen.vacf H bu R w)) (am_ang (SCGen.vacf H bx R w))
    rw [abs_sub_comm (am_ang (SCGen.vacf H bu R w))] at hlip
    calc |SCGen.vacf H bx R w - SCGen.vacf H bu R w|
        = |Real.tanh (am_ang (SCGen.vacf H bu R w)) ^ 2 -
            Real.tanh (am_ang (SCGen.vacf H bx R w)) ^ 2| := by congr 1; linarith
      _ ≤ 2 * |am_ang (SCGen.vacf H bx R w) - am_ang (SCGen.vacf H bu R w)| := hlip
      _ ≤ 2 * (((d : ℝ) + 1) * (am_A0 d * (Real.sqrt Cmass *
            Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ)))))) := by linarith
      _ = 2 * am_A0 d * ((d : ℝ) + 1) * Real.sqrt Cmass *
            Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ))) := by ring
  -- Combine children at the root (R, w) for Term 2 (complex)
  have hterm2 : ‖SCGen.vacf H (actC d b₀ Ch y) R w - ((SCGen.vacf H bx R w : ℝ) : ℂ)‖ ≤
      48 * s8_delta d * ((d : ℝ) + 1) * Real.sqrt Cmass *
        Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ))) := by
    set zc : Fin L.length → ℂ := fun j =>
      s8_cAng (SCGen.vacf H (actC d b₀ Ch y) (L[j.1]).1 (L[j.1]).2)
    set rx : Fin L.length → ℝ := fun j =>
      am_ang (SCGen.vacf H bx (L[j.1]).1 (L[j.1]).2)
    have hrec_y : s8_cAng (SCGen.vacf H (actC d b₀ Ch y) R w) = s8_angFc (b₀ w) zc := by
      have h1 := s8_cAng_rec hd hLlen hord hb₀ hZ
        (fun Q hQT z hzQ => ⟨(hnear_all Q hQT z hzQ).2.2.2.1, (hnear_all Q hQT z hzQ).2.2.2.2⟩)
        hRT hwR hwCh (by rw [hL, SCGen.length_kids])
      rw [h1]; congr 1; funext j
      have hget : (SCGen.kids (R.erase w) (ord R w))[(j : ℕ)]? = some (L[j.1]) :=
        List.getElem?_eq_getElem j.2
      rw [hget]
    have hrec_x : am_ang (SCGen.vacf H bx R w) = CriticalCounting.angF (b₀ w) rx := by
      have hZx : ∀ Q ⊆ R, SCGen.Zf H bx Q ≠ 0 := fun Q _ =>
        (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hbx0 Q)).ne'
      have hrec := SCGen.op_rec bx hwR (ord R w) (SCGen.sdiff_ord_eq_delN hord R w) hZx
      have hbxw : bx w = b₀ w := by simp [hbx, s8_actR, hwCh]
      rw [hbxw, ← hL, ← Fin.prod_univ_fun_getElem] at hrec
      exact (SCAng.angF_ang (hb₀ w).1
        (fun j : Fin L.length => SCGen.vacf H bx (L[j.1]).1 (L[j.1]).2)
        (fun j => lt_of_lt_of_le (by positivity) (SCGen.vacf_bounds (G := H) hbx0 hbx1 _ _).1)
        (fun j => (SCGen.vacf_bounds (G := H) hbx0 hbx1 _ _).2) hrec).symm
    have hclose_j : ∀ j : Fin L.length, ‖zc j - (rx j : ℂ)‖ ≤ s8_delta d := fun j => by
      obtain ⟨hq2, hqsub, -, -, -⟩ := s8_child_props hdeg hord hwR hfar (List.getElem_mem j.2)
      exact (hnear_all _ (hqsub.trans ((erase_subset w R).trans hRT)) _ hq2).2.2.2.2
    have hrlip := s8_angFc_root_lip hd hLlen (hb₀ w).1 rx zc hclose_j
    rw [← hrec_y, ← hrec_x] at hrlip
    have hang_bd : ‖s8_cAng (SCGen.vacf H (actC d b₀ Ch y) R w) -
        (am_ang (SCGen.vacf H bx R w) : ℂ)‖ ≤
        4 * ((d : ℝ) + 1) * (s8_delta d * (Real.sqrt Cmass *
          Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ))))) := by
      refine hrlip.trans ?_
      have hnn : 0 ≤ s8_delta d * (Real.sqrt Cmass *
          Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ)))) :=
        mul_nonneg (s8_delta_pos d).le (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      calc 4 * ∑ j : Fin L.length, ‖zc j - (rx j : ℂ)‖
          ≤ 4 * ∑ _j : Fin L.length, s8_delta d * (Real.sqrt Cmass *
              Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ => hchild_cplx L[j.1] (List.getElem_mem _)) (by norm_num)
        _ = 4 * ((L.length : ℝ) * (s8_delta d * (Real.sqrt Cmass *
              Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ)))))) := by simp
        _ ≤ 4 * (((d : ℝ) + 1) * (s8_delta d * (Real.sqrt Cmass *
              Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ)))))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hLlen) hnn) (by norm_num)
        _ = _ := by ring
    -- pass from cAng back to vacf via csech²
    have hcsq_y := (hnear_all R hRT w hwR).2.2.2.1
    have hclose_w := (hnear_all R hRT w hwR).2.2.2.2
    have hvb_w := SCGen.vacf_bounds (G := H) hbx0 hbx1 R w
    have hcsq_x : (Real.cosh (am_ang (SCGen.vacf H bx R w)))⁻¹ ^ 2 = SCGen.vacf H bx R w := by
      rw [inv_pow, am_cosh_ang_sq (lt_of_lt_of_le (by positivity) hvb_w.1) hvb_w.2]
      field_simp
    calc ‖SCGen.vacf H (actC d b₀ Ch y) R w - ((SCGen.vacf H bx R w : ℝ) : ℂ)‖
        = ‖s8_csech (s8_cAng (SCGen.vacf H (actC d b₀ Ch y) R w)) ^ 2 -
            (((Real.cosh (am_ang (SCGen.vacf H bx R w)))⁻¹ ^ 2 : ℝ) : ℂ)‖ := by
          rw [hcsq_y, hcsq_x]
      _ ≤ 12 * ‖s8_cAng (SCGen.vacf H (actC d b₀ Ch y) R w) -
            (am_ang (SCGen.vacf H bx R w) : ℂ)‖ :=
          s8_norm_csech_sq_sub_real_le (hclose_w.trans (s8_delta_le d))
      _ ≤ 12 * (4 * ((d : ℝ) + 1) * (s8_delta d * (Real.sqrt Cmass *
            Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ)))))) := by linarith
      _ = 48 * s8_delta d * ((d : ℝ) + 1) * Real.sqrt Cmass *
            Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ))) := by ring
  -- Combine Term 1 + Term 2 by triangle inequality
  have htri : ‖SCGen.vacf H (actC d b₀ Ch y) R w - SCGen.vacf H (actC d b₀ Ch (cl u)) R w‖ ≤
      ‖SCGen.vacf H (actC d b₀ Ch y) R w - ((SCGen.vacf H bx R w : ℝ) : ℂ)‖ +
        |SCGen.vacf H bx R w - SCGen.vacf H bu R w| := by
    rw [s8_actC_cl_eq, s8_vacf_ofReal]
    have heq : SCGen.vacf H (actC d b₀ Ch y) R w - ((SCGen.vacf H bu R w : ℝ) : ℂ) =
        (SCGen.vacf H (actC d b₀ Ch y) R w - ((SCGen.vacf H bx R w : ℝ) : ℂ)) +
          (((SCGen.vacf H bx R w - SCGen.vacf H bu R w : ℝ)) : ℂ) := by push_cast; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hcomb : ‖SCGen.vacf H (actC d b₀ Ch y) R w - SCGen.vacf H (actC d b₀ Ch (cl u)) R w‖ ≤
      (2 * am_A0 d + 48 * s8_delta d) * ((d : ℝ) + 1) * Real.sqrt Cmass *
        Real.exp (-(Real.log d / 10 * ((m - 1 : ℕ) : ℝ))) := by
    linarith
  have hcoef_nn : 0 ≤ (2 * am_A0 d + 48 * s8_delta d) * ((d : ℝ) + 1) * Real.sqrt Cmass :=
    mul_nonneg (mul_nonneg (by linarith [cs_A0_pos hd, s8_delta_pos d]) (by positivity))
      (Real.sqrt_nonneg _)
  calc ‖SCGen.vacf H (actC d b₀ Ch y) R w - SCGen.vacf H (actC d b₀ Ch (cl u)) R w‖
      ≤ (2 * am_A0 d + 48 * s8_delta d) * ((d : ℝ) + 1) * Real.sqrt Cmass *
          (Real.exp (Real.log d / 10) * Real.exp (-(Real.log d / 10 * m))) :=
        hcomb.trans (mul_le_mul_of_nonneg_left (s8_exp_pred_le hc_pos m) hcoef_nn)
    _ = ((2 * am_A0 d + 48 * s8_delta d) * ((d : ℝ) + 1) * Real.sqrt Cmass *
          Real.exp (Real.log d / 10)) * Real.exp (-(Real.log d / 10 * m)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-! ## 6. Log-ratio bound, algebraic identities, changed roots, and main theorem -/

private def s8_logLip (r₀ : ℝ) : ℝ :=
  max (3 / r₀) (2 * (Real.log (2 / r₀) + Real.pi) / r₀)

private lemma s8_logLip_nonneg {r₀ : ℝ} (hr₀ : 0 < r₀) :
    0 ≤ s8_logLip r₀ :=
  le_trans (by positivity) (le_max_left _ _)

/-- On the annulus `r₀ ≤ ‖z‖ ≤ 2` (`0 < r₀ ≤ 1`), `log (z₁ / z₂)` is Lipschitz in `‖z₁ - z₂‖`. -/
private lemma s8_log_ratio {r₀ : ℝ} (hr₀ : 0 < r₀) (hr1 : r₀ ≤ 1) {z₁ z₂ : ℂ}
    (h1l : r₀ ≤ ‖z₁‖) (h1u : ‖z₁‖ ≤ 2) (h2l : r₀ ≤ ‖z₂‖) (h2u : ‖z₂‖ ≤ 2) :
    Complex.exp (Complex.log (z₁ / z₂)) = z₁ / z₂ ∧
      ‖Complex.log (z₁ / z₂)‖ ≤ s8_logLip r₀ * ‖z₁ - z₂‖ := by
  have hz1 : z₁ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hz2 : z₂ ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨Complex.exp_log (div_ne_zero hz1 hz2), ?_⟩
  by_cases hsmall : ‖z₁ - z₂‖ ≤ r₀ / 2
  · set w := (z₁ - z₂) / z₂ with hw
    have heq : z₁ / z₂ = 1 + w := by rw [hw]; field_simp; ring
    have hwn : ‖w‖ ≤ 1 / 2 := by
      rw [hw, norm_div, div_le_iff₀ (by linarith)]
      linarith
    have hlog := Complex.norm_log_one_add_half_le_self hwn
    rw [← heq] at hlog
    have hwn2 : ‖w‖ ≤ ‖z₁ - z₂‖ / r₀ := by
      rw [hw, norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hr₀ h2l
    calc ‖Complex.log (z₁ / z₂)‖ ≤ (3 / 2) * (‖z₁ - z₂‖ / r₀) := by linarith
      _ ≤ (3 / r₀) * ‖z₁ - z₂‖ := by
          rw [show (3 / 2) * (‖z₁ - z₂‖ / r₀) = (3 / (2 * r₀)) * ‖z₁ - z₂‖ by ring]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [div_le_div_iff₀ (by positivity) hr₀]; linarith
      _ ≤ s8_logLip r₀ * ‖z₁ - z₂‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · push Not at hsmall
    have hrat_u : ‖z₁ / z₂‖ ≤ 2 / r₀ := by
      rw [norm_div]; exact div_le_div₀ (by norm_num) h1u hr₀ h2l
    have hrat_l : (2 / r₀)⁻¹ ≤ ‖z₁ / z₂‖ := by
      rw [norm_div, inv_div]
      exact div_le_div₀ (by positivity) h1l (by linarith) h2u
    have h2r : 1 ≤ 2 / r₀ := by rw [le_div_iff₀ hr₀]; linarith
    have hlog_abs : |Real.log ‖z₁ / z₂‖| ≤ Real.log (2 / r₀) := by
      rw [abs_le]
      constructor
      · rw [← Real.log_inv]
        exact Real.log_le_log (by positivity) hrat_l
      · exact Real.log_le_log (norm_pos_iff.2 (div_ne_zero hz1 hz2)) hrat_u
    have hnorm_log : ‖Complex.log (z₁ / z₂)‖ ≤ Real.log (2 / r₀) + Real.pi := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.log_re, Complex.log_im]
      exact add_le_add hlog_abs (Complex.abs_arg_le_pi _)
    have h1le : 1 ≤ 2 / r₀ * ‖z₁ - z₂‖ := by
      rw [div_mul_eq_mul_div, one_le_div hr₀]; linarith
    have hM0 : 0 ≤ Real.log (2 / r₀) + Real.pi :=
      add_nonneg (Real.log_nonneg h2r) Real.pi_pos.le
    calc ‖Complex.log (z₁ / z₂)‖ ≤ (Real.log (2 / r₀) + Real.pi) * 1 := by linarith
      _ ≤ (Real.log (2 / r₀) + Real.pi) * (2 / r₀ * ‖z₁ - z₂‖) :=
          mul_le_mul_of_nonneg_left h1le hM0
      _ = (2 * (Real.log (2 / r₀) + Real.pi) / r₀) * ‖z₁ - z₂‖ := by ring
      _ ≤ s8_logLip r₀ * ‖z₁ - z₂‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- `occf_T(v) = b_v · vacf_T(v) · ∏_{kids} vacf`. -/
private lemma s8_occf_eq_mul_vacf_prod {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → K) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) {T : Finset V} {v : V} (hv : v ∈ T)
    (hZ : ∀ R ⊆ T, SCGen.Zf H b R ≠ 0) :
    SCGen.occf H b T v =
      b v * SCGen.vacf H b T v *
        ((SCGen.kids (T.erase v) (ord T v)).map (fun p => SCGen.vacf H b p.1 p.2)).prod := by
  have hT := hZ T subset_rfl
  rw [SCGen.occf_self b hv, SCGen.vacf_kids_prod b (ord T v) (SCGen.sdiff_ord_eq_delN hord T v) hZ]
  unfold SCGen.vacf
  field_simp

/-- `varf_T(v) = occf_T(v) · vacf_T(v)` whenever `Zf(T) ≠ 0`. -/
private lemma s8_varf_eq_occf_mul_vacf {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → K) {T : Finset V} {v : V} (hv : v ∈ T)
    (hZ : SCGen.Zf H b T ≠ 0) :
    SCGen.varf H b T v = SCGen.occf H b T v * SCGen.vacf H b T v := by
  unfold SCGen.varf
  congr 1
  rw [SCGen.occf_self b hv]
  unfold SCGen.vacf
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hZ, one_mul, SCGen.Zf_delete b hv]

/-- `occf_T(v) = 1 - vacf_T(v)` whenever `Zf(T) ≠ 0`. -/
private lemma s8_occf_eq_one_sub_vacf {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → K) {T : Finset V} {v : V} (hv : v ∈ T)
    (hZ : SCGen.Zf H b T ≠ 0) :
    SCGen.occf H b T v = 1 - SCGen.vacf H b T v := by
  rw [SCGen.occf_self b hv]
  unfold SCGen.vacf
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hZ, SCGen.Zf_delete b hv]
  ring

/-- Real occupancy lower bound `p_T(v) ≥ b_v / ((1+λ)^{d+1} + λ)`. -/
private lemma s8_real_occ_lower {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {H : SimpleGraph V} [DecidableRel H.Adj] (hdeg : ∀ v, H.degree v ≤ d + 1)
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) {lam : ℝ} (hbl : ∀ v, b v ≤ lam)
    {T : Finset V} {v : V} (hv : v ∈ T) :
    b v / ((1 + lam) ^ (d + 1) + lam) ≤ SCGen.occf H b T v := by
  have hlam : 0 ≤ lam := (hb0 v).trans (hbl v)
  have hmono : ∀ S R : Finset V, S ⊆ R → SCGen.Zf H b S ≤ SCGen.Zf H b R := fun S R hSR => by
    unfold SCGen.Zf
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_)
      (fun J _ _ => Finset.prod_nonneg fun u _ => hb0 u)
    rw [SCGen.op_mem_indepSets] at hJ ⊢
    exact ⟨hJ.1.trans hSR, hJ.2⟩
  have hZpos : ∀ S, 0 < SCGen.Zf H b S := fun S => lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 S)
  have herase : ∀ (R : Finset V) (u : V), SCGen.Zf H b R ≤ (1 + lam) * SCGen.Zf H b (R.erase u) := by
    intro R u
    by_cases hu : u ∈ R
    · rw [SCGen.Zf_delete b hu]
      have h1 : SCGen.Zf H b (delN H R u) ≤ SCGen.Zf H b (R.erase u) :=
        hmono _ _ (filter_subset _ _)
      have h2 := mul_le_mul (hbl u) h1 (hZpos _).le hlam
      linarith
    · rw [erase_eq_of_notMem hu]; nlinarith [hZpos R]
  have hsdiff : ∀ (R F : Finset V), SCGen.Zf H b R ≤ (1 + lam) ^ F.card * SCGen.Zf H b (R \ F) := by
    intro R F
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
      rw [card_insert_of_notMem ha, pow_succ]
      have e : R \ insert a F = (R \ F).erase a := by
        ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      rw [e]
      calc SCGen.Zf H b R ≤ (1 + lam) ^ F.card * SCGen.Zf H b (R \ F) := ih
        _ ≤ (1 + lam) ^ F.card * ((1 + lam) * SCGen.Zf H b ((R \ F).erase a)) :=
            mul_le_mul_of_nonneg_left (herase _ a) (by positivity)
        _ = _ := by ring
  have hvac_le : SCGen.Zf H b T ≤ ((1 + lam) ^ (d + 1) + lam) * SCGen.Zf H b (delN H T v) := by
    rw [SCGen.Zf_delete b hv]
    have e : delN H T v = (T.erase v) \ H.neighborFinset v := by
      ext y; simp [delN, mem_sdiff, mem_neighborFinset]
    have h1 := hsdiff (T.erase v) (H.neighborFinset v)
    rw [← e] at h1
    have hcard : (1 + lam) ^ (H.neighborFinset v).card ≤ (1 + lam) ^ (d + 1) := by
      apply pow_le_pow_right₀ (by linarith)
      rw [card_neighborFinset_eq_degree]; exact hdeg v
    have h2 : b v * SCGen.Zf H b (delN H T v) ≤ lam * SCGen.Zf H b (delN H T v) :=
      mul_le_mul_of_nonneg_right (hbl v) (hZpos _).le
    have h3 : (1 + lam) ^ (H.neighborFinset v).card * SCGen.Zf H b (delN H T v) ≤
        (1 + lam) ^ (d + 1) * SCGen.Zf H b (delN H T v) :=
      mul_le_mul_of_nonneg_right hcard (hZpos _).le
    linarith
  rw [SCGen.occf_self b hv, div_le_div_iff₀ (by positivity) (hZpos T)]
  nlinarith [mul_le_mul_of_nonneg_left hvac_le (hb0 v)]

private lemma s8_list_prod_div {α : Type*} (L : List α) (f g : α → ℂ)
    (hg : ∀ x ∈ L, g x ≠ 0) :
    (L.map g).prod * (L.map (fun x => f x / g x)).prod = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    have hga : g a ≠ 0 := hg a List.mem_cons_self
    have hrec := ih (fun x hx => hg x (List.mem_cons_of_mem a hx))
    calc g a * (L.map g).prod * (f a / g a * (L.map (fun x => f x / g x)).prod)
        = (g a * (f a / g a)) * ((L.map g).prod * (L.map (fun x => f x / g x)).prod) := by ring
      _ = f a * (L.map f).prod := by rw [mul_div_cancel₀ _ hga, hrec]

private lemma s8_norm_list_sum_le {α : Type*} (L : List α) (f : α → ℂ) {B : ℝ}
    (hf : ∀ x ∈ L, ‖f x‖ ≤ B) : ‖(L.map f).sum‖ ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := hf a List.mem_cons_self
    have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    calc ‖f a + (L.map f).sum‖ ≤ ‖f a‖ + ‖(L.map f).sum‖ := norm_add_le _ _
      _ ≤ B + (L.length : ℝ) * B := add_le_add h1 h2
      _ = ((L.length : ℝ) + 1) * B := by ring

/-- **[S8]** `s8_decay_proof` (`proof/sparse.md:98-100`), frozen statement `S8Stmt d` from
`ZFStmt d` and `RPCStmt d`. -/
theorem s8_decay_proof {d : ℕ} (hd : 2 ≤ d)
    (H_zf_near : ZFStmt d)
    (H_root_paths : RPCStmt d) :
    S8Stmt d := by
  intro a ha
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hlc := lamc_pos hd
  have hc_pos : 0 < Real.log d / 10 := by
    have : 0 < Real.log d := Real.log_pos (by linarith)
    linarith
  obtain ⟨L_zf, hL_zf⟩ := H_zf_near (s8_eps d) (s8_eps_pos hd)
  obtain ⟨L_rpc, C_rpc, hCrpc0, hL_rpc⟩ := H_root_paths
  refine ⟨max L_zf L_rpc, fun L hL => ?_⟩
  obtain ⟨τ, hτ, hZF_L⟩ := hL_zf L ((le_max_left _ _).trans hL)
  have hRPC_L := hL_rpc L ((le_max_right _ _).trans hL)
  set c : ℝ := Real.log d / 10 with hc
  set r₀ : ℝ := 1 / (2 * (1 + lamc d)) with hr₀
  have hr₀_pos : 0 < r₀ := by rw [hr₀]; positivity
  have hr₀_le1 : r₀ ≤ 1 := by rw [hr₀, div_le_one (by positivity)]; linarith
  set Cmass := C_rpc / (1 - (d : ℝ) ^ (-(1 / 5 : ℝ))) with hCmass
  set Cvac := max 3 ((2 * am_A0 d + 48 * s8_delta d) * ((d : ℝ) + 1) *
    Real.sqrt Cmass * Real.exp c) with hCvac
  have hCvac0 : 0 ≤ Cvac := le_trans (by norm_num) (le_max_left _ _)
  set Cunch := (2 + ((d : ℝ) + 1) * Real.exp c) * (s8_logLip r₀ * Cvac) with hCunch
  have hCunch0 : 0 ≤ Cunch :=
    mul_nonneg (by positivity) (mul_nonneg (s8_logLip_nonneg hr₀_pos) hCvac0)
  set Cch := 3 * ((1 + lamc d) ^ (d + 1) + lamc d) / (lamc d * a / 2) with hCch
  have hCch0 : 0 ≤ Cch := by rw [hCch]; positivity
  refine ⟨τ, c, max Cunch Cch, hτ, hc_pos, le_trans hCunch0 (le_max_left _ _), ?_⟩
  intro V _ _ H _ X par hdeg hpar T hT b₀ hb₀ Ch hChX u hu y hy
  -- extract a nearest real vector x for y on Ch
  have hx_ex : ∀ i, ∃ r : ℝ, i ∈ Ch → 0 ≤ r ∧ r ≤ 1 ∧ ‖y i - (r : ℂ)‖ ≤ τ := fun i => by
    by_cases hi : i ∈ Ch
    · obtain ⟨r, hr0, hr1, hrn⟩ := hy i hi
      exact ⟨r, fun _ => ⟨hr0, hr1, hrn⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hx_ex
  have hu1 : ∀ i ∈ Ch, 0 ≤ u i ∧ u i ≤ 1 := fun i hi =>
    ⟨(hu i hi).1, by linarith [(hu i hi).2]⟩
  have hx1 : ∀ i ∈ Ch, 0 ≤ x i ∧ x i ≤ 1 := fun i hi =>
    ⟨(hx i hi).1, (hx i hi).2.1⟩
  obtain ⟨hZ_y, hZF_x⟩ := hZF_L V H X par hdeg hpar T hT b₀ hb₀ Ch hChX y hy
  have hZF_near : ∀ R ⊆ T, ∀ z ∈ R,
      ‖SCGen.vacf H (actC d b₀ Ch y) R z - SCGen.vacf H (actC d b₀ Ch (cl x)) R z‖ ≤ s8_eps d :=
    hZF_x x hx
  have hRPC_T : ∀ v : V, ∀ l : ℕ, ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v i ≤
      C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l :=
    hRPC_L V H X par hdeg hpar T hT
  set bx := s8_actR d b₀ Ch x with hbx
  set bu := s8_actR d b₀ Ch u with hbu
  have hbx_bd := s8_actR_bounds hd hb₀ hx1
  have hbu_bd := s8_actR_bounds hd hb₀ hu1
  have hZ_u : ∀ R ⊆ T, SCGen.Zf H (actC d b₀ Ch (cl u)) R ≠ 0 := fun R _ => by
    rw [s8_actC_cl_eq, s8_Zf_ofReal]
    exact Complex.ofReal_ne_zero.2
      (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := H) (fun v => (hbu_bd v).1) R)).ne'
  -- annulus bounds on vacf_y and vacf_u for every R ⊆ T, z ∈ R
  have hann_y : ∀ R ⊆ T, ∀ z ∈ R,
      r₀ ≤ ‖SCGen.vacf H (actC d b₀ Ch y) R z‖ ∧ ‖SCGen.vacf H (actC d b₀ Ch y) R z‖ ≤ 2 := by
    intro R hRT z hzR
    have hvb := SCGen.vacf_bounds (G := H) (fun v => (hbx_bd v).1) (fun v => (hbx_bd v).2) R z
    have hzf := hZF_near R hRT z hzR
    rw [s8_actC_cl_eq, s8_vacf_ofReal] at hzf
    obtain ⟨-, hre, hle, -, -⟩ := s8_cAng_near_real hd hvb.1 hvb.2 hzf
    exact ⟨hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)), hle⟩
  have hann_u : ∀ R ⊆ T, ∀ z ∈ R,
      r₀ ≤ ‖SCGen.vacf H (actC d b₀ Ch (cl u)) R z‖ ∧
        ‖SCGen.vacf H (actC d b₀ Ch (cl u)) R z‖ ≤ 2 := by
    intro R _ z _
    have hvb := SCGen.vacf_bounds (G := H) (fun v => (hbu_bd v).1) (fun v => (hbu_bd v).2) R z
    rw [s8_actC_cl_eq, s8_vacf_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le (by positivity) hvb.1)]
    refine ⟨?_, by linarith [hvb.2]⟩
    have : r₀ ≤ 1 / (1 + lamc d) := by
      rw [hr₀, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith [hvb.1]
  constructor
  -- Part A: unchanged site v ∈ T, v ∉ Ch, 0 < b₀ v, PathFar H T v Ch m
  · intro v hvT hvCh _ m hfar
    let ord : Finset V → V → List V := fun S w => ((S.erase w).filter (H.Adj w)).toList
    have hord : SCGen.IsSlotOrder H ord := SCGen.isSlotOrder_canon
    set kids_v := SCGen.kids (T.erase v) (ord T v) with hkids
    have hkids_len : kids_v.length ≤ d + 1 := by
      rw [hkids, SCGen.length_kids]; exact s8_root_len_le hdeg hord T v
    let logV : Finset V × V → ℂ := fun p =>
      Complex.log (SCGen.vacf H (actC d b₀ Ch y) p.1 p.2 /
        SCGen.vacf H (actC d b₀ Ch (cl u)) p.1 p.2)
    set ℓ₀ : ℂ := logV (T, v) with hℓ₀
    set ℓk : ℂ := (kids_v.map logV).sum with hℓk
    have hlogLip0 : 0 ≤ s8_logLip r₀ := s8_logLip_nonneg hr₀_pos
    have h0 := s8_log_ratio hr₀_pos hr₀_le1 (hann_y T subset_rfl v hvT).1
      (hann_y T subset_rfl v hvT).2 (hann_u T subset_rfl v hvT).1 (hann_u T subset_rfl v hvT).2
    have hv0 := s8_vac_decay hd hdeg hChX hb₀ hu1 hx1 hZ_y hZF_near hCrpc0 hRPC_T subset_rfl hvT hfar
    have hℓ₀_bd : ‖ℓ₀‖ ≤ s8_logLip r₀ * Cvac * Real.exp (-(c * m)) := by
      calc ‖ℓ₀‖ ≤ s8_logLip r₀ * ‖SCGen.vacf H (actC d b₀ Ch y) T v -
            SCGen.vacf H (actC d b₀ Ch (cl u)) T v‖ := h0.2
        _ ≤ s8_logLip r₀ * (Cvac * Real.exp (-(c * m))) :=
            mul_le_mul_of_nonneg_left hv0 hlogLip0
        _ = s8_logLip r₀ * Cvac * Real.exp (-(c * m)) := by ring
    have hℓk_bd : ‖ℓk‖ ≤ ((d : ℝ) + 1) * Real.exp c * (s8_logLip r₀ * Cvac) *
        Real.exp (-(c * m)) := by
      have hpt : ∀ p ∈ kids_v, ‖logV p‖ ≤
          Real.exp c * (s8_logLip r₀ * Cvac) * Real.exp (-(c * m)) := by
        intro p hp
        obtain ⟨hp2, hpsub, -, -, hpfar⟩ := s8_child_props hdeg hord hvT hfar hp
        have hpT : p.1 ⊆ T := hpsub.trans (erase_subset v T)
        have hlr := s8_log_ratio hr₀_pos hr₀_le1 (hann_y p.1 hpT p.2 hp2).1
          (hann_y p.1 hpT p.2 hp2).2 (hann_u p.1 hpT p.2 hp2).1 (hann_u p.1 hpT p.2 hp2).2
        have hvp := s8_vac_decay hd hdeg hChX hb₀ hu1 hx1 hZ_y hZF_near hCrpc0 hRPC_T hpT hp2 hpfar
        calc ‖logV p‖ ≤ s8_logLip r₀ * (Cvac * Real.exp (-(c * ((m - 1 : ℕ) : ℝ)))) :=
              hlr.2.trans (mul_le_mul_of_nonneg_left hvp hlogLip0)
          _ = (s8_logLip r₀ * Cvac) * Real.exp (-(c * ((m - 1 : ℕ) : ℝ))) := by ring
          _ ≤ (s8_logLip r₀ * Cvac) * (Real.exp c * Real.exp (-(c * m))) :=
              mul_le_mul_of_nonneg_left (s8_exp_pred_le hc_pos m) (mul_nonneg hlogLip0 hCvac0)
          _ = Real.exp c * (s8_logLip r₀ * Cvac) * Real.exp (-(c * m)) := by ring
      have hB0 : 0 ≤ Real.exp c * (s8_logLip r₀ * Cvac) * Real.exp (-(c * m)) :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hlogLip0 hCvac0)) (Real.exp_pos _).le
      calc ‖ℓk‖ ≤ (kids_v.length : ℝ) * (Real.exp c * (s8_logLip r₀ * Cvac) * Real.exp (-(c * m))) :=
            s8_norm_list_sum_le kids_v logV hpt
        _ ≤ ((d : ℝ) + 1) * (Real.exp c * (s8_logLip r₀ * Cvac) * Real.exp (-(c * m))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hkids_len) hB0
        _ = ((d : ℝ) + 1) * Real.exp c * (s8_logLip r₀ * Cvac) * Real.exp (-(c * m)) := by ring
    have hexp0 : Complex.exp ℓ₀ =
        SCGen.vacf H (actC d b₀ Ch y) T v / SCGen.vacf H (actC d b₀ Ch (cl u)) T v := h0.1
    have hexpk : Complex.exp ℓk =
        (kids_v.map (fun p => SCGen.vacf H (actC d b₀ Ch y) p.1 p.2 /
          SCGen.vacf H (actC d b₀ Ch (cl u)) p.1 p.2)).prod := by
      rw [hℓk, Complex.exp_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨hp2, hpsub, -, -, -⟩ := s8_child_props hdeg hord hvT hfar hp
      have hpT : p.1 ⊆ T := hpsub.trans (erase_subset v T)
      exact (s8_log_ratio hr₀_pos hr₀_le1 (hann_y p.1 hpT p.2 hp2).1
        (hann_y p.1 hpT p.2 hp2).2 (hann_u p.1 hpT p.2 hp2).1 (hann_u p.1 hpT p.2 hp2).2).1
    have hvu_ne : SCGen.vacf H (actC d b₀ Ch (cl u)) T v ≠ 0 :=
      norm_pos_iff.1 (by linarith [(hann_u T subset_rfl v hvT).1])
    have hvk_ne : ∀ p ∈ kids_v, SCGen.vacf H (actC d b₀ Ch (cl u)) p.1 p.2 ≠ 0 := by
      intro p hp
      obtain ⟨hp2, hpsub, -, -, -⟩ := s8_child_props hdeg hord hvT hfar hp
      have hpT : p.1 ⊆ T := hpsub.trans (erase_subset v T)
      exact norm_pos_iff.1 (by linarith [(hann_u p.1 hpT p.2 hp2).1])
    have hbyv : actC d b₀ Ch y v = actC d b₀ Ch (cl u) v := by
      unfold actC; rw [if_neg hvCh, if_neg hvCh]
    have hocc_id : SCGen.occf H (actC d b₀ Ch y) T v =
        SCGen.occf H (actC d b₀ Ch (cl u)) T v * Complex.exp (ℓ₀ + ℓk) := by
      rw [s8_occf_eq_mul_vacf_prod (actC d b₀ Ch y) hord hvT hZ_y,
        s8_occf_eq_mul_vacf_prod (actC d b₀ Ch (cl u)) hord hvT hZ_u,
        Complex.exp_add, hexp0, hexpk, hbyv, ← hkids]
      have hprod := s8_list_prod_div kids_v (fun p => SCGen.vacf H (actC d b₀ Ch y) p.1 p.2)
        (fun p => SCGen.vacf H (actC d b₀ Ch (cl u)) p.1 p.2) hvk_ne
      calc actC d b₀ Ch (cl u) v * SCGen.vacf H (actC d b₀ Ch y) T v *
            (kids_v.map (fun p => SCGen.vacf H (actC d b₀ Ch y) p.1 p.2)).prod
          = actC d b₀ Ch (cl u) v *
              (SCGen.vacf H (actC d b₀ Ch (cl u)) T v *
                (SCGen.vacf H (actC d b₀ Ch y) T v / SCGen.vacf H (actC d b₀ Ch (cl u)) T v)) *
              ((kids_v.map (fun p => SCGen.vacf H (actC d b₀ Ch (cl u)) p.1 p.2)).prod *
                (kids_v.map (fun p => SCGen.vacf H (actC d b₀ Ch y) p.1 p.2 /
                  SCGen.vacf H (actC d b₀ Ch (cl u)) p.1 p.2)).prod) := by
            rw [mul_div_cancel₀ _ hvu_ne, hprod]
        _ = _ := by ring
    refine ⟨ℓ₀ + ℓk, (ℓ₀ + ℓk) + ℓ₀, ?_, ?_, hocc_id, ?_⟩
    · have h1 : ‖ℓ₀ + ℓk‖ ≤ Cunch * Real.exp (-(c * m)) := by
        have hnn : 0 ≤ s8_logLip r₀ * Cvac * Real.exp (-(c * m)) :=
          mul_nonneg (mul_nonneg hlogLip0 hCvac0) (Real.exp_pos _).le
        have htri := norm_add_le ℓ₀ ℓk
        rw [hCunch]; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have h2 : ‖(ℓ₀ + ℓk) + ℓ₀‖ ≤ Cunch * Real.exp (-(c * m)) := by
        have htri1 := norm_add_le (ℓ₀ + ℓk) ℓ₀
        have htri2 := norm_add_le ℓ₀ ℓk
        rw [hCunch]; nlinarith
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · rw [s8_varf_eq_occf_mul_vacf (actC d b₀ Ch y) hvT (hZ_y T subset_rfl),
        s8_varf_eq_occf_mul_vacf (actC d b₀ Ch (cl u)) hvT (hZ_u T subset_rfl),
        hocc_id, Complex.exp_add (ℓ₀ + ℓk) ℓ₀, hexp0]
      field_simp
  -- Part B: changed root v ∈ T, v ∈ Ch
  · intro v hvT hvCh
    have hy_occ : ‖SCGen.occf H (actC d b₀ Ch y) T v‖ ≤ 3 := by
      rw [s8_occf_eq_one_sub_vacf (actC d b₀ Ch y) hvT (hZ_y T subset_rfl)]
      have := (hann_y T subset_rfl v hvT).2
      calc ‖(1 : ℂ) - SCGen.vacf H (actC d b₀ Ch y) T v‖
          ≤ ‖(1 : ℂ)‖ + ‖SCGen.vacf H (actC d b₀ Ch y) T v‖ := norm_sub_le _ _
        _ ≤ 1 + 2 := by rw [norm_one]; linarith
        _ = 3 := by norm_num
    have hbu_low : lamc d * a / 2 ≤ bu v := by
      simp only [hbu, s8_actR, if_pos hvCh, rootAct]
      obtain ⟨hu0, hua⟩ := hu v hvCh
      have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
      have hden : 1 + u v / ((d : ℝ) - 1) ≤ 2 := by
        have h1 : u v / ((d : ℝ) - 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith
      have hden0 : 0 < 1 + u v / ((d : ℝ) - 1) := by
        have : 0 ≤ u v / ((d : ℝ) - 1) := div_nonneg hu0 (by linarith)
        linarith
      exact div_le_div₀ (mul_nonneg hlc.le (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) hlc.le) hden0 hden
    have hu_occ : (lamc d * a / 2) / ((1 + lamc d) ^ (d + 1) + lamc d) ≤
        ‖SCGen.occf H (actC d b₀ Ch (cl u)) T v‖ := by
      rw [s8_actC_cl_eq, s8_occf_ofReal, Complex.norm_real, Real.norm_eq_abs]
      have hlow := s8_real_occ_lower hdeg (fun z => (hbu_bd z).1) (fun z => (hbu_bd z).2) hvT
      have h1 : (lamc d * a / 2) / ((1 + lamc d) ^ (d + 1) + lamc d) ≤
          bu v / ((1 + lamc d) ^ (d + 1) + lamc d) :=
        div_le_div_of_nonneg_right hbu_low (by positivity)
      exact (h1.trans hlow).trans (le_abs_self _)
    have hCch_mul : 3 ≤ Cch * ‖SCGen.occf H (actC d b₀ Ch (cl u)) T v‖ := by
      have h := mul_le_mul_of_nonneg_left hu_occ hCch0
      have h3 : Cch * ((lamc d * a / 2) / ((1 + lamc d) ^ (d + 1) + lamc d)) = 3 := by
        rw [hCch]; field_simp
      linarith
    calc ‖SCGen.occf H (actC d b₀ Ch y) T v‖ ≤ 3 := hy_occ
      _ ≤ Cch * ‖SCGen.occf H (actC d b₀ Ch (cl u)) T v‖ := hCch_mul
      _ ≤ max Cunch Cch * ‖SCGen.occf H (actC d b₀ Ch (cl u)) T v‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

namespace N

/-- **[S8]** `N.s8_decay` (`proof/sparse.md:98-100`), plan signature (`PlanSigs.lean:40`). -/
theorem s8_decay {d : ℕ} (hd : 2 ≤ d)
    (H_zf_near : ZFStmt d)
    (H_root_paths : RPCStmt d) :
    S8Stmt d :=
  s8_decay_proof hd H_zf_near H_root_paths

end N

end SCSparse
end CritFPTAS

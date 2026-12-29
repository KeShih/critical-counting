import CritFPTAS.SCSparseDefsNodes
import CritFPTAS.AngularContraction
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.MeanValue

/-!
# SPARSE-CORE node [ZF] `zf_near`

Proves `ZFStmt d` (`SCSparseDefs.lean:458`) from `RPCStmt d` (`SCSparseDefs.lean:444`),
following `proof/sparse.md:88-96`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SimpleGraph Complex

/-! ## Section 1: Elementary bounds on `lamc`, `rootAct`, and right-half-plane `csqrt` -/

section elem

private lemma zf_near_lamc_le_four {d : ℕ} (hd : 2 ≤ d) : lamc d ≤ 4 := by
  by_cases hd2 : d = 2
  · subst hd2; unfold lamc; norm_num
  · have hd3 : 3 ≤ d := by omega
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have hm0 : (0 : ℝ) < m := by linarith
    have h1 : (1 + (m : ℝ)⁻¹) ^ m ≤ Real.exp 1 := by
      calc (1 + (m : ℝ)⁻¹) ^ m ≤ (Real.exp (m : ℝ)⁻¹) ^ m := by
            gcongr; linarith [Real.add_one_le_exp ((m : ℝ)⁻¹)]
        _ = Real.exp ((m : ℝ) * (m : ℝ)⁻¹) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by rw [mul_inv_cancel₀ hm0.ne']
    have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : (1 + (m : ℝ)⁻¹) ≤ 3 / 2 := by
      have : (m : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, one_div_le_one_div hm0 (by norm_num)]; linarith
      linarith
    have h3 : (m : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, one_div_le_one_div hm0 (by norm_num)]; linarith
    have hlam : lamc (m + 1) = (1 + (m : ℝ)⁻¹) ^ m * (1 + (m : ℝ)⁻¹) * (m : ℝ)⁻¹ := by
      unfold lamc
      push_cast
      have hsub : ((m : ℝ) + 1) - 1 = (m : ℝ) := by ring
      rw [hsub, pow_succ, pow_succ]
      have hdiv : ((m : ℝ) + 1) / (m : ℝ) = 1 + (m : ℝ)⁻¹ := by field_simp
      rw [← hdiv, div_pow]
      field_simp
      rw [pow_succ]; ring
    rw [hlam]
    have hp1 : 0 ≤ (1 + (m : ℝ)⁻¹) ^ m := by positivity
    have hp2 : 0 ≤ 1 + (m : ℝ)⁻¹ := by positivity
    have hp3 : 0 ≤ (m : ℝ)⁻¹ := by positivity
    nlinarith [mul_le_mul (h1.trans hexp) h2 hp2 (by norm_num : (0 : ℝ) ≤ 3)]

private lemma zf_near_rootAct_bounds {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 ≤ SCArms.rootAct d u ∧ SCArms.rootAct d u ≤ lamc d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hden : (1 : ℝ) ≤ 1 + u / ((d : ℝ) - 1) := by
    have : 0 ≤ u / ((d : ℝ) - 1) := div_nonneg h0 hd1.le; linarith
  have hlc : 0 < lamc d := lamc_pos hd
  unfold SCArms.rootAct
  constructor
  · exact div_nonneg (mul_nonneg hlc.le (by linarith)) (by linarith)
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

private lemma zf_near_rootActC_ofReal (d : ℕ) (u : ℝ) :
    rootActC d (u : ℂ) = ((SCArms.rootAct d u : ℝ) : ℂ) := by
  unfold rootActC SCArms.rootAct
  push_cast
  rfl

private lemma zf_near_rootActC_sub_le {d : ℕ} (hd : 2 ≤ d) {τ : ℝ} (hτ : τ ≤ 1 / 2)
    {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) {y : ℂ} (hy : ‖y - (x : ℂ)‖ ≤ τ) :
    ‖rootActC d y - (SCArms.rootAct d x : ℂ)‖ ≤ 16 * τ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hd1p : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hlc0 : 0 < lamc d := lamc_pos hd
  have hlc4 : lamc d ≤ 4 := zf_near_lamc_le_four hd
  set Dx : ℝ := 1 + x / ((d : ℝ) - 1) with hDx
  set Dy : ℂ := 1 + y / ((d : ℂ) - 1) with hDy
  have hDx1 : 1 ≤ Dx := by
    have : 0 ≤ x / ((d : ℝ) - 1) := div_nonneg hx0 hd1p.le; linarith
  have hDdiff : ‖Dy - (Dx : ℂ)‖ ≤ τ := by
    have hsub : Dy - (Dx : ℂ) = (y - (x : ℂ)) / (((d : ℝ) - 1 : ℝ) : ℂ) := by
      simp only [hDy, hDx]; push_cast; ring
    rw [hsub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd1p]
    exact (div_le_iff₀ hd1p).2 (by nlinarith [norm_nonneg (y - (x : ℂ))])
  have hDy_ge : (1 / 2 : ℝ) ≤ ‖Dy‖ := by
    have hrev := norm_sub_norm_le (Dx : ℂ) Dy
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hrev
    linarith
  have hDy0 : Dy ≠ 0 := norm_pos_iff.1 (by linarith)
  have hDx0 : (Dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hd1c : ((d : ℂ) - 1) ≠ 0 := by
    have : ((d : ℂ) - 1) = (((d : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_ne_zero.2 hd1p.ne'
  have hid : rootActC d y - (SCArms.rootAct d x : ℂ) =
      -((lamc d : ℂ) * (y - (x : ℂ)) * (((d : ℝ) / ((d : ℝ) - 1) : ℝ) : ℂ)) / (Dy * (Dx : ℂ)) := by
    rw [← zf_near_rootActC_ofReal]
    unfold rootActC
    have hDy' : 1 + y / ((d : ℂ) - 1) = Dy := rfl
    have hDx' : 1 + (x : ℂ) / ((d : ℂ) - 1) = (Dx : ℂ) := by simp only [hDx]; push_cast; rfl
    rw [hDy', hDx']
    field_simp [hDy0, hDx0]
    simp only [hDy, hDx]
    push_cast
    field_simp [hd1c]
    ring
  rw [hid, norm_div, norm_neg, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlc0,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hd1p),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < Dx)]
  have hratio : (d : ℝ) / ((d : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hd1p]; linarith
  have hnum : lamc d * ‖y - (x : ℂ)‖ * ((d : ℝ) / ((d : ℝ) - 1)) ≤ 8 * τ := by
    have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hy
    calc lamc d * ‖y - (x : ℂ)‖ * ((d : ℝ) / ((d : ℝ) - 1))
        ≤ 4 * τ * 2 := by gcongr
      _ = 8 * τ := by ring
  have hden : (1 / 2 : ℝ) ≤ ‖Dy‖ * Dx := by nlinarith
  rw [div_le_iff₀ (by linarith : 0 < ‖Dy‖ * Dx)]
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hy
  nlinarith

/-- Right-half-plane complex square root. -/
private def zf_near_csqrt (w : ℂ) : ℂ :=
  ⟨Real.sqrt ((‖w‖ + w.re) / 2),
    if 0 ≤ w.im then Real.sqrt ((‖w‖ - w.re) / 2) else -Real.sqrt ((‖w‖ - w.re) / 2)⟩

private lemma zf_near_csqrt_re_nonneg (w : ℂ) : 0 ≤ (zf_near_csqrt w).re :=
  Real.sqrt_nonneg _

private lemma zf_near_csqrt_sq (w : ℂ) : zf_near_csqrt w ^ 2 = w := by
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have h1 : 0 ≤ (‖w‖ + w.re) / 2 := by linarith [(abs_le.1 hre).1]
  have h2 : 0 ≤ (‖w‖ - w.re) / 2 := by linarith [(abs_le.1 hre).2]
  have hnormsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  apply Complex.ext
  · simp only [sq, Complex.mul_re, zf_near_csqrt]
    split_ifs <;> simp only [mul_neg, neg_mul, neg_neg, Real.mul_self_sqrt h1, Real.mul_self_sqrt h2] <;> ring
  · simp only [sq, Complex.mul_im, zf_near_csqrt]
    have hprod : Real.sqrt ((‖w‖ + w.re) / 2) * Real.sqrt ((‖w‖ - w.re) / 2) = |w.im| / 2 := by
      rw [← Real.sqrt_mul h1]
      have harg : (‖w‖ + w.re) / 2 * ((‖w‖ - w.re) / 2) = (w.im / 2) ^ 2 := by
        nlinarith [hnormsq]
      rw [harg, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    split_ifs with him
    · rw [abs_of_nonneg him] at hprod; linarith
    · have him' : w.im < 0 := lt_of_not_ge him
      rw [abs_of_neg him'] at hprod; linarith

private lemma zf_near_csqrt_ofReal {r : ℝ} (hr : 0 ≤ r) :
    zf_near_csqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  apply Complex.ext
  · simp [zf_near_csqrt, Real.norm_eq_abs, abs_of_nonneg hr]
  · simp [zf_near_csqrt, Real.norm_eq_abs, abs_of_nonneg hr]

private lemma zf_near_norm_csqrt_sub_le (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖zf_near_csqrt w - (Real.sqrt r : ℂ)‖ ≤ Real.sqrt ‖w - (r : ℂ)‖ := by
  set s := zf_near_csqrt w
  set a := Real.sqrt r
  have ha : 0 ≤ a := Real.sqrt_nonneg r
  have hsre : 0 ≤ s.re := zf_near_csqrt_re_nonneg w
  have hle : ‖s - (a : ℂ)‖ ≤ ‖s + (a : ℂ)‖ := by
    have hsq : ‖s - (a : ℂ)‖ ^ 2 ≤ ‖s + (a : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero]
      nlinarith
    nlinarith [norm_nonneg (s - (a : ℂ)), norm_nonneg (s + (a : ℂ))]
  have hprod : (s - (a : ℂ)) * (s + (a : ℂ)) = w - (r : ℂ) := by
    have : (s - (a : ℂ)) * (s + (a : ℂ)) = s ^ 2 - ((a : ℂ) ^ 2) := by ring
    rw [this, zf_near_csqrt_sq, ← Complex.ofReal_pow, Real.sq_sqrt hr]
  have hsq2 : ‖s - (a : ℂ)‖ ^ 2 ≤ ‖w - (r : ℂ)‖ := by
    calc ‖s - (a : ℂ)‖ ^ 2 = ‖s - (a : ℂ)‖ * ‖s - (a : ℂ)‖ := sq _
      _ ≤ ‖s - (a : ℂ)‖ * ‖s + (a : ℂ)‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = ‖(s - (a : ℂ)) * (s + (a : ℂ))‖ := (norm_mul _ _).symm
      _ = ‖w - (r : ℂ)‖ := by rw [hprod]
  exact Real.le_sqrt_of_sq_le hsq2

end elem

/-! ## Section 2: Complex hyperbolic maps `csech`, `ctanh`, `csqrt1`, `casinh` -/

section hyp

private def zf_near_csech (ζ : ℂ) : ℂ := (Complex.cosh ζ)⁻¹
private def zf_near_ctanh (ζ : ℂ) : ℂ := Complex.sinh ζ / Complex.cosh ζ
private def zf_near_csqrt1 (w : ℂ) : ℂ := Complex.exp (Complex.log (w ^ 2 + 1) / 2)
private def zf_near_casinh (w : ℂ) : ℂ := Complex.log (w + zf_near_csqrt1 w)

private def zf_near_stripHalf : Set ℂ := {ζ | |ζ.im| ≤ 1 / 2}
private def zf_near_Kw : Set ℂ := {w | -(1 / 4 : ℝ) ≤ w.re ∧ |w.im| ≤ 1 / 4}

private lemma zf_near_convex_stripHalf : Convex ℝ zf_near_stripHalf := by
  intro x hx y hy a b ha hb hab
  show |(a • x + b • y).im| ≤ 1 / 2
  have him : (a • x + b • y).im = a * x.im + b * y.im := by
    simp [Complex.real_smul]
  rw [him]
  calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (1 / 2) + b * (1 / 2) := add_le_add
        (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 / 2 := by linarith

private lemma zf_near_convex_Kw : Convex ℝ zf_near_Kw := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
    rw [hre]; nlinarith [hx.1, hy.1]
  · have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
    rw [him]
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (1 / 4) + b * (1 / 4) := add_le_add
          (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 / 4 := by linarith

private lemma zf_near_abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  have h1 := Real.cosh_sub_sinh x
  have h2 := Real.cosh_add_sinh x
  have e1 := Real.exp_pos (-x)
  have e2 := Real.exp_pos x
  rw [abs_le]; constructor <;> linarith

private lemma zf_near_cosh_split (ζ : ℂ) :
    Complex.cosh ζ = ((Real.cosh ζ.re * Real.cos ζ.im : ℝ) : ℂ) +
      ((Real.sinh ζ.re * Real.sin ζ.im : ℝ) : ℂ) * I := by
  conv_lhs => rw [← Complex.re_add_im ζ]
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private lemma zf_near_sinh_split (ζ : ℂ) :
    Complex.sinh ζ = ((Real.sinh ζ.re * Real.cos ζ.im : ℝ) : ℂ) +
      ((Real.cosh ζ.re * Real.sin ζ.im : ℝ) : ℂ) * I := by
  conv_lhs => rw [← Complex.re_add_im ζ]
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private lemma zf_near_norm_cosh_ge {ζ : ℂ} (hζ : ζ ∈ zf_near_stripHalf) :
    (1 / 2 : ℝ) * Real.cosh ζ.re ≤ ‖Complex.cosh ζ‖ := by
  have hcos : (1 / 2 : ℝ) ≤ Real.cos ζ.im := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := ζ.im)
    have h2 : ζ.im ^ 2 ≤ 1 / 4 := by
      have : |ζ.im| ≤ 1 / 2 := hζ
      nlinarith [sq_abs ζ.im, abs_nonneg ζ.im]
    linarith
  have hre : (Complex.cosh ζ).re = Real.cosh ζ.re * Real.cos ζ.im := by
    rw [zf_near_cosh_split]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  calc (1 / 2 : ℝ) * Real.cosh ζ.re
      ≤ Real.cosh ζ.re * Real.cos ζ.im := by nlinarith [Real.cosh_pos ζ.re]
    _ ≤ |(Complex.cosh ζ).re| := by rw [hre]; exact le_abs_self _
    _ ≤ ‖Complex.cosh ζ‖ := Complex.abs_re_le_norm _

private lemma zf_near_cosh_ne_zero {ζ : ℂ} (hζ : ζ ∈ zf_near_stripHalf) :
    Complex.cosh ζ ≠ 0 := by
  have h1 := zf_near_norm_cosh_ge hζ
  have h2 := Real.cosh_pos ζ.re
  exact norm_pos_iff.1 (by linarith)

private lemma zf_near_norm_csech_le {ζ : ℂ} (hζ : ζ ∈ zf_near_stripHalf) :
    ‖zf_near_csech ζ‖ ≤ 2 := by
  unfold zf_near_csech
  rw [norm_inv]
  have h1 := zf_near_norm_cosh_ge hζ
  have h2 : (1 : ℝ) ≤ Real.cosh ζ.re := Real.one_le_cosh ζ.re
  have h3 : (1 / 2 : ℝ) ≤ ‖Complex.cosh ζ‖ := by linarith
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

private lemma zf_near_norm_sinh_le (ζ : ℂ) : ‖Complex.sinh ζ‖ ≤ 2 * Real.cosh ζ.re := by
  rw [zf_near_sinh_split]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  have hsh := zf_near_abs_sinh_le_cosh ζ.re
  have hc := Real.cosh_pos ζ.re
  have hcos : |Real.cos ζ.im| ≤ 1 := Real.abs_cos_le_one _
  have hsin : |Real.sin ζ.im| ≤ 1 := Real.abs_sin_le_one _
  rw [abs_of_pos hc]
  nlinarith [abs_nonneg (Real.sinh ζ.re), abs_nonneg (Real.cos ζ.im), abs_nonneg (Real.sin ζ.im)]

private lemma zf_near_norm_ctanh_le {ζ : ℂ} (hζ : ζ ∈ zf_near_stripHalf) :
    ‖zf_near_ctanh ζ‖ ≤ 4 := by
  unfold zf_near_ctanh
  rw [norm_div]
  have h1 := zf_near_norm_cosh_ge hζ
  have h2 := zf_near_norm_sinh_le ζ
  have hc := Real.cosh_pos ζ.re
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma zf_near_hasDerivAt_csech {ζ : ℂ} (hζ : ζ ∈ zf_near_stripHalf) :
    HasDerivAt zf_near_csech (-(zf_near_ctanh ζ * zf_near_csech ζ)) ζ := by
  have hne := zf_near_cosh_ne_zero hζ
  have h := (Complex.hasDerivAt_cosh ζ).inv hne
  refine h.congr_deriv ?_
  unfold zf_near_ctanh zf_near_csech
  field_simp [hne]

private lemma zf_near_hasDerivAt_ctanh {ζ : ℂ} (hζ : ζ ∈ zf_near_stripHalf) :
    HasDerivAt zf_near_ctanh (zf_near_csech ζ ^ 2) ζ := by
  have hne := zf_near_cosh_ne_zero hζ
  have h := (Complex.hasDerivAt_sinh ζ).div (Complex.hasDerivAt_cosh ζ) hne
  refine h.congr_deriv ?_
  unfold zf_near_csech
  have hid := Complex.cosh_sq_sub_sinh_sq ζ
  field_simp [hne]
  linear_combination hid

private lemma zf_near_norm_csech_sub_le {ζ ζ₀ : ℂ} (hζ : ζ ∈ zf_near_stripHalf)
    (hζ₀ : ζ₀ ∈ zf_near_stripHalf) :
    ‖zf_near_csech ζ - zf_near_csech ζ₀‖ ≤ 8 * ‖ζ - ζ₀‖ := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := zf_near_csech)
    (f' := fun z => -(zf_near_ctanh z * zf_near_csech z)) ?_ ?_ zf_near_convex_stripHalf hζ₀ hζ
  · intro z hz; exact (zf_near_hasDerivAt_csech hz).hasDerivWithinAt
  · intro z hz
    rw [norm_neg, norm_mul]
    have h1 := zf_near_norm_ctanh_le hz
    have h2 := zf_near_norm_csech_le hz
    nlinarith [norm_nonneg (zf_near_ctanh z), norm_nonneg (zf_near_csech z)]

private lemma zf_near_norm_ctanh_sub_le {ζ ζ₀ : ℂ} (hζ : ζ ∈ zf_near_stripHalf)
    (hζ₀ : ζ₀ ∈ zf_near_stripHalf) :
    ‖zf_near_ctanh ζ - zf_near_ctanh ζ₀‖ ≤ 4 * ‖ζ - ζ₀‖ := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := zf_near_ctanh)
    (f' := fun z => zf_near_csech z ^ 2) ?_ ?_ zf_near_convex_stripHalf hζ₀ hζ
  · intro z hz; exact (zf_near_hasDerivAt_ctanh hz).hasDerivWithinAt
  · intro z hz
    rw [norm_pow]
    have h2 := zf_near_norm_csech_le hz
    nlinarith [norm_nonneg (zf_near_csech z)]

private lemma zf_near_norm_csech_sq_sub_le {ζ ζ₀ : ℂ} (hζ : ζ ∈ zf_near_stripHalf)
    (hζ₀ : ζ₀ ∈ zf_near_stripHalf) :
    ‖zf_near_csech ζ ^ 2 - zf_near_csech ζ₀ ^ 2‖ ≤ 32 * ‖ζ - ζ₀‖ := by
  have e : zf_near_csech ζ ^ 2 - zf_near_csech ζ₀ ^ 2 =
      (zf_near_csech ζ - zf_near_csech ζ₀) * (zf_near_csech ζ + zf_near_csech ζ₀) := by ring
  rw [e, norm_mul]
  have h1 := zf_near_norm_csech_sub_le hζ hζ₀
  have h2 : ‖zf_near_csech ζ + zf_near_csech ζ₀‖ ≤ 4 :=
    (norm_add_le _ _).trans (by linarith [zf_near_norm_csech_le hζ, zf_near_norm_csech_le hζ₀])
  nlinarith [norm_nonneg (zf_near_csech ζ - zf_near_csech ζ₀),
    norm_nonneg (zf_near_csech ζ + zf_near_csech ζ₀)]

private lemma zf_near_sq_add_one_re {w : ℂ} (hw : w ∈ zf_near_Kw) :
    (15 / 16 : ℝ) ≤ (w ^ 2 + 1).re := by
  have hre : (w ^ 2 + 1).re = w.re ^ 2 - w.im ^ 2 + 1 := by
    simp [sq]
  rw [hre]
  have him : w.im ^ 2 ≤ 1 / 16 := by
    have : |w.im| ≤ 1 / 4 := hw.2
    nlinarith [sq_abs w.im, abs_nonneg w.im]
  nlinarith [sq_nonneg w.re]

private lemma zf_near_sq_add_one_mem_slit {w : ℂ} (hw : w ∈ zf_near_Kw) :
    w ^ 2 + 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  linarith [zf_near_sq_add_one_re hw]

private lemma zf_near_csqrt1_sq {w : ℂ} (hw : w ∈ zf_near_Kw) :
    zf_near_csqrt1 w ^ 2 = w ^ 2 + 1 := by
  unfold zf_near_csqrt1
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero,
    Complex.exp_log (Complex.slitPlane_ne_zero (zf_near_sq_add_one_mem_slit hw))]

private lemma zf_near_norm_csqrt1_ge {w : ℂ} (hw : w ∈ zf_near_Kw) :
    (1 / 2 : ℝ) ≤ ‖zf_near_csqrt1 w‖ := by
  have h1 : (15 / 16 : ℝ) ≤ ‖w ^ 2 + 1‖ :=
    le_trans (zf_near_sq_add_one_re hw) ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have h2 : ‖zf_near_csqrt1 w‖ ^ 2 = ‖w ^ 2 + 1‖ := by
    rw [← norm_pow, zf_near_csqrt1_sq hw]
  nlinarith [norm_nonneg (zf_near_csqrt1 w)]

private lemma zf_near_csqrt1_ne_zero {w : ℂ} (hw : w ∈ zf_near_Kw) :
    zf_near_csqrt1 w ≠ 0 :=
  norm_pos_iff.1 (by linarith [zf_near_norm_csqrt1_ge hw])

private lemma zf_near_re_csqrt1_gt_half {w : ℂ} (hw : w ∈ zf_near_Kw) :
    (1 / 2 : ℝ) < (zf_near_csqrt1 w).re := by
  unfold zf_near_csqrt1
  rw [Complex.exp_re]
  have hpos : 0 < (w ^ 2 + 1).re := by linarith [zf_near_sq_add_one_re hw]
  have hnorm : (15 / 16 : ℝ) ≤ ‖w ^ 2 + 1‖ :=
    le_trans (zf_near_sq_add_one_re hw) ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have harg : |Complex.arg (w ^ 2 + 1)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hpos)
  have hcos_pos : 0 < Real.cos (Complex.arg (w ^ 2 + 1) / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    rw [abs_lt] at harg
    constructor <;> linarith [Real.pi_pos]
  have hcos_arg : 0 < Real.cos (Complex.arg (w ^ 2 + 1)) := by
    rw [Complex.cos_arg (Complex.slitPlane_ne_zero (zf_near_sq_add_one_mem_slit hw))]
    exact div_pos hpos (by linarith)
  have hcos_dbl : Real.cos (Complex.arg (w ^ 2 + 1)) =
      2 * Real.cos (Complex.arg (w ^ 2 + 1) / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
      Real.cos_two_mul (Complex.arg (w ^ 2 + 1) / 2)
  have hcos : (3 / 5 : ℝ) ≤ Real.cos (Complex.arg (w ^ 2 + 1) / 2) := by
    nlinarith
  have hre_log : (Complex.log (w ^ 2 + 1) / 2).re = Real.log ‖w ^ 2 + 1‖ / 2 := by
    rw [Complex.div_ofNat_re, Complex.log_re]
  have him_log : (Complex.log (w ^ 2 + 1) / 2).im = Complex.arg (w ^ 2 + 1) / 2 := by
    rw [Complex.div_ofNat_im, Complex.log_im]
  rw [hre_log, him_log]
  have hexp_sq : Real.exp (Real.log ‖w ^ 2 + 1‖ / 2) ^ 2 = ‖w ^ 2 + 1‖ := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith)]
  have hexp_ge : (9 / 10 : ℝ) ≤ Real.exp (Real.log ‖w ^ 2 + 1‖ / 2) := by
    nlinarith [Real.exp_pos (Real.log ‖w ^ 2 + 1‖ / 2)]
  nlinarith [Real.exp_pos (Real.log ‖w ^ 2 + 1‖ / 2)]

private lemma zf_near_add_csqrt1_mem_slit {w : ℂ} (hw : w ∈ zf_near_Kw) :
    w + zf_near_csqrt1 w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.add_re]
  linarith [hw.1, zf_near_re_csqrt1_gt_half hw]

private lemma zf_near_cosh_casinh {w : ℂ} (hw : w ∈ zf_near_Kw) :
    Complex.cosh (zf_near_casinh w) = zf_near_csqrt1 w := by
  set s := zf_near_csqrt1 w
  have hs2 : s ^ 2 = w ^ 2 + 1 := zf_near_csqrt1_sq hw
  have hws : w + s ≠ 0 := Complex.slitPlane_ne_zero (zf_near_add_csqrt1_mem_slit hw)
  have hexp : Complex.exp (zf_near_casinh w) = w + s := Complex.exp_log hws
  have hinv : (w + s)⁻¹ = s - w := by
    rw [inv_eq_iff_eq_inv]
    have hprod : (s - w) * (w + s) = 1 := by
      have : (s - w) * (w + s) = s ^ 2 - w ^ 2 := by ring
      rw [this, hs2]; ring
    exact (inv_eq_of_mul_eq_one_right hprod).symm
  rw [Complex.cosh, Complex.exp_neg, hexp, hinv]
  ring

private lemma zf_near_inv_one_add_sq_eq_csech_sq {w : ℂ} (hw : w ∈ zf_near_Kw) :
    (1 + w ^ 2)⁻¹ = zf_near_csech (zf_near_casinh w) ^ 2 := by
  unfold zf_near_csech
  rw [zf_near_cosh_casinh hw, inv_pow, zf_near_csqrt1_sq hw, add_comm]

private lemma zf_near_hasDerivAt_csqrt1 {w : ℂ} (hw : w ∈ zf_near_Kw) :
    HasDerivAt zf_near_csqrt1 (w / zf_near_csqrt1 w) w := by
  have h1 : HasDerivAt (fun u : ℂ => u ^ 2 + 1) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).add_const (1 : ℂ)
  have h2 := ((h1.clog (zf_near_sq_add_one_mem_slit hw)).div_const 2).cexp
  refine h2.congr_deriv ?_
  have hsne : zf_near_csqrt1 w ≠ 0 := zf_near_csqrt1_ne_zero hw
  have hsq : zf_near_csqrt1 w ^ 2 = w ^ 2 + 1 := zf_near_csqrt1_sq hw
  have hne : w ^ 2 + 1 ≠ 0 := Complex.slitPlane_ne_zero (zf_near_sq_add_one_mem_slit hw)
  show zf_near_csqrt1 w * (2 * w / (w ^ 2 + 1) / 2) = w / zf_near_csqrt1 w
  rw [← hsq]
  field_simp [hsne]

private lemma zf_near_hasDerivAt_casinh {w : ℂ} (hw : w ∈ zf_near_Kw) :
    HasDerivAt zf_near_casinh (1 / zf_near_csqrt1 w) w := by
  have h := ((hasDerivAt_id w).add (zf_near_hasDerivAt_csqrt1 hw)).clog
    (zf_near_add_csqrt1_mem_slit hw)
  refine h.congr_deriv ?_
  have hsne : zf_near_csqrt1 w ≠ 0 := zf_near_csqrt1_ne_zero hw
  have hws : w + zf_near_csqrt1 w ≠ 0 := Complex.slitPlane_ne_zero (zf_near_add_csqrt1_mem_slit hw)
  simp only [Pi.add_apply, id_eq]
  field_simp [hsne, hws]
  ring

private lemma zf_near_hasDerivAt_div_csqrt1 {w : ℂ} (hw : w ∈ zf_near_Kw) :
    HasDerivAt (fun u : ℂ => u / zf_near_csqrt1 u) (1 / zf_near_csqrt1 w ^ 3) w := by
  have hsne := zf_near_csqrt1_ne_zero hw
  have h := (hasDerivAt_id w).div (zf_near_hasDerivAt_csqrt1 hw) hsne
  refine h.congr_deriv ?_
  have hsq : zf_near_csqrt1 w ^ 2 = w ^ 2 + 1 := zf_near_csqrt1_sq hw
  simp only [id_eq]
  field_simp [hsne]
  linear_combination hsq

private lemma zf_near_norm_div_csqrt1_sub_le {w w₀ : ℂ} (hw : w ∈ zf_near_Kw)
    (hw₀ : w₀ ∈ zf_near_Kw) :
    ‖w / zf_near_csqrt1 w - w₀ / zf_near_csqrt1 w₀‖ ≤ 8 * ‖w - w₀‖ := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => u / zf_near_csqrt1 u) (f' := fun u => 1 / zf_near_csqrt1 u ^ 3)
    ?_ ?_ zf_near_convex_Kw hw₀ hw
  · intro u hu; exact (zf_near_hasDerivAt_div_csqrt1 hu).hasDerivWithinAt
  · intro u hu
    rw [norm_div, norm_one, norm_pow]
    have h1 := zf_near_norm_csqrt1_ge hu
    have hpow : (1 / 8 : ℝ) ≤ ‖zf_near_csqrt1 u‖ ^ 3 := by
      have hsq : (1 / 4 : ℝ) ≤ ‖zf_near_csqrt1 u‖ ^ 2 := by nlinarith
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith

private lemma zf_near_csech_ofReal (x : ℝ) :
    zf_near_csech (x : ℂ) = (((Real.cosh x)⁻¹ : ℝ) : ℂ) := by
  simp [zf_near_csech, ← Complex.ofReal_cosh]

private lemma zf_near_ctanh_ofReal (x : ℝ) :
    zf_near_ctanh (x : ℂ) = (Real.tanh x : ℂ) := by
  simp [zf_near_ctanh, Real.tanh_eq_sinh_div_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]

private lemma zf_near_csqrt1_ofReal (r : ℝ) :
    zf_near_csqrt1 (r : ℂ) = (Real.sqrt (1 + r ^ 2) : ℂ) := by
  have hu : (0 : ℝ) < r ^ 2 + 1 := by positivity
  have e : Real.sqrt (1 + r ^ 2) = Real.exp (Real.log (r ^ 2 + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), add_comm]; ring_nf
  unfold zf_near_csqrt1
  have hcast : (r : ℂ) ^ 2 + 1 = ((r ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, ← Complex.ofReal_log hu.le, e, Complex.ofReal_exp]
  push_cast; ring_nf

private lemma zf_near_casinh_ofReal (r : ℝ) :
    zf_near_casinh (r : ℂ) = (Real.arsinh r : ℂ) := by
  have hpos : 0 ≤ r + Real.sqrt (1 + r ^ 2) := by
    rw [← Real.exp_arsinh]; exact (Real.exp_pos _).le
  unfold zf_near_casinh
  rw [zf_near_csqrt1_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_log hpos]
  rfl

end hyp

/-! ## Section 3: One-step perturbation of the angular map and (C5) weight bound -/

section onestep

private lemma zf_near_one_add_pow_le {α : ℝ} (hα : 0 ≤ α) :
    ∀ k : ℕ, 2 * (k : ℝ) * α ≤ 1 → (1 + α) ^ k ≤ 1 + 2 * (k : ℝ) * α
  | 0, _ => by simp
  | k + 1, hk => by
      have hk' : 2 * (k : ℝ) * α ≤ 1 := by
        have : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
        nlinarith
      have ih := zf_near_one_add_pow_le hα k hk'
      rw [pow_succ]
      push_cast at hk ⊢
      nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + α)]

private lemma zf_near_prod_sub_prod_le {ι : Type*} (s : Finset ι) (u v : ι → ℂ) {α : ℝ}
    (hα : 0 ≤ α) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) (huv : ∀ i ∈ s, ‖u i - v i‖ ≤ α) :
    ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ ≤ (1 + α) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hs := ih (fun i hi => hv i (mem_insert_of_mem hi)) (fun i hi => huv i (mem_insert_of_mem hi))
    have hva := hv a (mem_insert_self a s)
    have hua := huv a (mem_insert_self a s)
    set P := ∏ i ∈ s, u i
    set Q := ∏ i ∈ s, v i
    have hQ : ‖Q‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i hi => hv i (mem_insert_of_mem hi))
    have hP : ‖P‖ ≤ (1 + α) ^ s.card := by
      have : ‖P‖ ≤ ‖P - Q‖ + ‖Q‖ := norm_le_norm_sub_add P Q
      linarith
    have e : u a * P - v a * Q = (u a - v a) * P + v a * (P - Q) := by ring
    rw [e]
    calc ‖(u a - v a) * P + v a * (P - Q)‖
        ≤ ‖(u a - v a) * P‖ + ‖v a * (P - Q)‖ := norm_add_le _ _
      _ = ‖u a - v a‖ * ‖P‖ + ‖v a‖ * ‖P - Q‖ := by rw [norm_mul, norm_mul]
      _ ≤ α * (1 + α) ^ s.card + 1 * ((1 + α) ^ s.card - 1) := by gcongr
      _ = (1 + α) ^ (s.card + 1) - 1 := by ring

/-- Weight `B j` in the one-step perturbation bound (depends only on real values and `γ`). -/
private def zf_near_B {k : ℕ} (s0 : ℝ) (z0 : Fin k → ℝ) (γ : ℝ) (j : Fin k) : ℝ :=
  let w0 := s0 * ∏ i : Fin k, (Real.cosh (z0 i))⁻¹
  |w0 / Real.sqrt (1 + w0 ^ 2) * Real.tanh (z0 j)| + γ

private lemma zf_near_B_nonneg {k : ℕ} (s0 : ℝ) (z0 : Fin k → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (j : Fin k) :
    0 ≤ zf_near_B s0 z0 γ j := by
  unfold zf_near_B; positivity

private lemma zf_near_B_le_two {k : ℕ} (s0 : ℝ) (z0 : Fin k → ℝ) {γ : ℝ} (hγ1 : γ ≤ 1)
    (j : Fin k) : zf_near_B s0 z0 γ j ≤ 2 := by
  unfold zf_near_B
  dsimp only
  set w0 := s0 * ∏ i : Fin k, (Real.cosh (z0 i))⁻¹
  have hw : |w0 / Real.sqrt (1 + w0 ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (by positivity)),
      div_le_one (Real.sqrt_pos.2 (by positivity))]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have ht : |Real.tanh (z0 j)| ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _),
      div_le_one (Real.cosh_pos _)]
    exact zf_near_abs_sinh_le_cosh _
  rw [abs_mul]
  nlinarith [abs_nonneg (w0 / Real.sqrt (1 + w0 ^ 2)), abs_nonneg (Real.tanh (z0 j))]

private lemma zf_near_w_pert {d k : ℕ} (hk : k ≤ d + 1) {s0 δs δ : ℝ}
    (hs00 : 0 ≤ s0) (hs02 : s0 ≤ 2) (hδs0 : 0 ≤ δs) (hδ0 : 0 ≤ δ)
    (hγ : 32 * δs + 516 * ((d : ℝ) + 1) * δ ≤ 1)
    {s : ℂ} (hs : ‖s - (s0 : ℂ)‖ ≤ δs) {z0 : Fin k → ℝ} {z : Fin k → ℂ}
    (hz : ∀ j, ‖z j - (z0 j : ℂ)‖ ≤ δ) :
    let w := s * ∏ j : Fin k, zf_near_csech (z j)
    let w0 := s0 * ∏ j : Fin k, (Real.cosh (z0 j))⁻¹
    ‖∏ j : Fin k, zf_near_csech (z j)‖ ≤ 2 ∧
    ‖w - (w0 : ℂ)‖ ≤ 2 * δs + 32 * ((d : ℝ) + 1) * δ ∧
    w ∈ zf_near_Kw := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hδhalf : δ ≤ 1 / 2 := by nlinarith
  have hstrip : ∀ j, z j ∈ zf_near_stripHalf := fun j => by
    show |(z j).im| ≤ 1 / 2
    have h1 : |(z j - (z0 j : ℂ)).im| ≤ ‖z j - (z0 j : ℂ)‖ := Complex.abs_im_le_norm _
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    linarith [hz j]
  have hstrip0 : ∀ j, (z0 j : ℂ) ∈ zf_near_stripHalf := fun j => by
    show |((z0 j : ℂ)).im| ≤ 1 / 2; simp
  have hv1 : ∀ j ∈ (univ : Finset (Fin k)), ‖zf_near_csech (z0 j : ℂ)‖ ≤ 1 := fun j _ => by
    rw [zf_near_csech_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (Real.cosh_pos _)), inv_le_one_iff₀]
    exact Or.inr (Real.one_le_cosh _)
  have huv : ∀ j ∈ (univ : Finset (Fin k)),
      ‖zf_near_csech (z j) - zf_near_csech (z0 j : ℂ)‖ ≤ 8 * δ := fun j _ =>
    (zf_near_norm_csech_sub_le (hstrip j) (hstrip0 j)).trans (by linarith [hz j])
  have hprod_sub := zf_near_prod_sub_prod_le (univ : Finset (Fin k))
    (fun j => zf_near_csech (z j)) (fun j => zf_near_csech (z0 j : ℂ))
    (by positivity) hv1 huv
  rw [Finset.card_univ, Fintype.card_fin] at hprod_sub
  have hkcast : (k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hk
  have h2ka : 2 * (k : ℝ) * (8 * δ) ≤ 1 := by nlinarith
  have hpow := zf_near_one_add_pow_le (by positivity : 0 ≤ 8 * δ) k h2ka
  have hPdiff : ‖∏ j : Fin k, zf_near_csech (z j) -
      ∏ j : Fin k, zf_near_csech (z0 j : ℂ)‖ ≤ 16 * ((d : ℝ) + 1) * δ := by
    have : 2 * (k : ℝ) * (8 * δ) ≤ 16 * ((d : ℝ) + 1) * δ := by nlinarith
    linarith
  have hP0norm : ‖∏ j : Fin k, zf_near_csech (z0 j : ℂ)‖ ≤ 1 := by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hv1
  have hPnorm : ‖∏ j : Fin k, zf_near_csech (z j)‖ ≤ 2 := by
    have h1 : ‖∏ j : Fin k, zf_near_csech (z j)‖ ≤
        ‖∏ j : Fin k, zf_near_csech (z j) - ∏ j : Fin k, zf_near_csech (z0 j : ℂ)‖ +
        ‖∏ j : Fin k, zf_near_csech (z0 j : ℂ)‖ := norm_le_norm_sub_add _ _
    nlinarith
  have hP0eq : ∏ j : Fin k, zf_near_csech (z0 j : ℂ) =
      ((∏ j : Fin k, (Real.cosh (z0 j))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ => zf_near_csech_ofReal _
  set P := ∏ j : Fin k, zf_near_csech (z j)
  set P0 := ∏ j : Fin k, zf_near_csech (z0 j : ℂ)
  have hwdiff : ‖s * P - ((s0 * ∏ j : Fin k, (Real.cosh (z0 j))⁻¹ : ℝ) : ℂ)‖ ≤
      2 * δs + 32 * ((d : ℝ) + 1) * δ := by
    rw [Complex.ofReal_mul, ← hP0eq]
    have e : s * P - (s0 : ℂ) * P0 = (s - (s0 : ℂ)) * P + (s0 : ℂ) * (P - P0) := by ring
    rw [e]
    calc ‖(s - (s0 : ℂ)) * P + (s0 : ℂ) * (P - P0)‖
        ≤ ‖(s - (s0 : ℂ)) * P‖ + ‖(s0 : ℂ) * (P - P0)‖ := norm_add_le _ _
      _ = ‖s - (s0 : ℂ)‖ * ‖P‖ + s0 * ‖P - P0‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs00]
      _ ≤ δs * 2 + 2 * (16 * ((d : ℝ) + 1) * δ) := by gcongr
      _ = 2 * δs + 32 * ((d : ℝ) + 1) * δ := by ring
  have hw0nn : 0 ≤ s0 * ∏ j : Fin k, (Real.cosh (z0 j))⁻¹ :=
    mul_nonneg hs00 (Finset.prod_nonneg fun j _ => (inv_pos.2 (Real.cosh_pos _)).le)
  have hqtr : 2 * δs + 32 * ((d : ℝ) + 1) * δ ≤ 1 / 4 := by nlinarith
  refine ⟨hPnorm, hwdiff, ?_, ?_⟩
  · have h1 := Complex.abs_re_le_norm (s * P - ((s0 * ∏ j : Fin k, (Real.cosh (z0 j))⁻¹ : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h1
    linarith [h1.1]
  · have h1 := Complex.abs_im_le_norm (s * P - ((s0 * ∏ j : Fin k, (Real.cosh (z0 j))⁻¹ : ℝ) : ℂ))
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    linarith

/-- One-step perturbation of `casinh (s * ∏ csech z_j)` along the straight segment. -/
private lemma zf_near_one_step {d k : ℕ} (hk : k ≤ d + 1) {s0 δs δ γ : ℝ}
    (hs00 : 0 ≤ s0) (hs02 : s0 ≤ 2) (hδs0 : 0 ≤ δs) (hδ0 : 0 ≤ δ)
    (hγdef : γ = 32 * δs + 516 * ((d : ℝ) + 1) * δ) (hγ : γ ≤ 1)
    {s : ℂ} (hs : ‖s - (s0 : ℂ)‖ ≤ δs) {z0 : Fin k → ℝ} {z : Fin k → ℂ}
    (hz : ∀ j, ‖z j - (z0 j : ℂ)‖ ≤ δ) :
    ‖zf_near_casinh (s * ∏ j : Fin k, zf_near_csech (z j)) -
        (Real.arsinh (s0 * ∏ j : Fin k, (Real.cosh (z0 j))⁻¹) : ℂ)‖ ≤
      4 * ‖s - (s0 : ℂ)‖ + ∑ j : Fin k, zf_near_B s0 z0 γ j * ‖z j - (z0 j : ℂ)‖ := by
  have hγ' : 32 * δs + 516 * ((d : ℝ) + 1) * δ ≤ 1 := hγdef ▸ hγ
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hδhalf : δ ≤ 1 / 2 := by nlinarith
  set S : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1 with hS
  have hSconv : Convex ℝ S := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨r1, hr1, rfl⟩
    rcases hb with ⟨r2, hr2, rfl⟩
    refine ⟨u * r1 + v * r2, ⟨by nlinarith [hr1.1, hr2.1], by nlinarith [hr1.2, hr2.2]⟩, ?_⟩
    simp [Complex.real_smul]
  set segS : ℂ → ℂ := fun t => (s0 : ℂ) + t * (s - (s0 : ℂ))
  set segZ : Fin k → ℂ → ℂ := fun j t => (z0 j : ℂ) + t * (z j - (z0 j : ℂ))
  set segW : ℂ → ℂ := fun t => segS t * ∏ j : Fin k, zf_near_csech (segZ j t)
  set g : ℂ → ℂ := fun t => zf_near_casinh (segW t)
  set w0 : ℝ := s0 * ∏ j : Fin k, (Real.cosh (z0 j))⁻¹
  have hw0Kw : (w0 : ℂ) ∈ zf_near_Kw := by
    refine ⟨?_, by simp⟩
    have : 0 ≤ w0 := mul_nonneg hs00 (Finset.prod_nonneg fun j _ => (inv_pos.2 (Real.cosh_pos _)).le)
    simp; linarith
  have hseg_bounds : ∀ t ∈ S, ‖segS t - (s0 : ℂ)‖ ≤ δs ∧
      (∀ j, ‖segZ j t - (z0 j : ℂ)‖ ≤ δ) ∧ (∀ j, segZ j t ∈ zf_near_stripHalf) := by
    rintro t ⟨r, ⟨hr0, hr1⟩, rfl⟩
    have hts : ‖segS (r : ℂ) - (s0 : ℂ)‖ ≤ δs := by
      have : segS (r : ℂ) - (s0 : ℂ) = (r : ℂ) * (s - (s0 : ℂ)) := by simp [segS]
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      nlinarith [norm_nonneg (s - (s0 : ℂ))]
    have htz : ∀ j, ‖segZ j (r : ℂ) - (z0 j : ℂ)‖ ≤ δ := fun j => by
      have : segZ j (r : ℂ) - (z0 j : ℂ) = (r : ℂ) * (z j - (z0 j : ℂ)) := by simp [segZ]
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      nlinarith [hz j, norm_nonneg (z j - (z0 j : ℂ))]
    have hst : ∀ j, segZ j (r : ℂ) ∈ zf_near_stripHalf := fun j => by
      show |(segZ j (r : ℂ)).im| ≤ 1 / 2
      have h1 : |(segZ j (r : ℂ) - (z0 j : ℂ)).im| ≤ ‖segZ j (r : ℂ) - (z0 j : ℂ)‖ :=
        Complex.abs_im_le_norm _
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
      linarith [htz j]
    exact ⟨hts, htz, hst⟩
  set g' : ℂ → ℂ := fun t =>
    (∏ j : Fin k, zf_near_csech (segZ j t)) / zf_near_csqrt1 (segW t) * (s - (s0 : ℂ)) -
      ∑ j : Fin k, (segW t / zf_near_csqrt1 (segW t)) * zf_near_ctanh (segZ j t) *
        (z j - (z0 j : ℂ))
  have hderiv : ∀ t ∈ S, HasDerivAt g (g' t) t := by
    intro t ht
    obtain ⟨hts, htz, hst⟩ := hseg_bounds t ht
    obtain ⟨_, _, hwKw⟩ := zf_near_w_pert hk hs00 hs02 hδs0 hδ0 hγ' hts htz
    have hdS : HasDerivAt segS (s - (s0 : ℂ)) t := by
      have h := ((hasDerivAt_id t).mul_const (s - (s0 : ℂ))).const_add (s0 : ℂ)
      simpa [segS] using h
    have hdZ : ∀ j : Fin k, HasDerivAt (fun u => zf_near_csech (segZ j u))
        (-(zf_near_ctanh (segZ j t) * zf_near_csech (segZ j t)) * (z j - (z0 j : ℂ))) t := by
      intro j
      have h1 : HasDerivAt (segZ j) (z j - (z0 j : ℂ)) t := by
        simpa [segZ] using ((hasDerivAt_id t).mul_const (z j - (z0 j : ℂ))).const_add (z0 j : ℂ)
      exact (zf_near_hasDerivAt_csech (hst j)).comp t h1
    have hdP := HasDerivAt.fun_finsetProd (u := (univ : Finset (Fin k)))
      (fun j _ => hdZ j)
    have hdW := hdS.mul hdP
    have hdG := (zf_near_hasDerivAt_casinh hwKw).comp t hdW
    refine hdG.congr_deriv ?_
    simp only [g', smul_eq_mul, segW]
    have hsum_eq : segS t * ∑ j : Fin k,
        (∏ i ∈ univ.erase j, zf_near_csech (segZ i t)) *
          (-(zf_near_ctanh (segZ j t) * zf_near_csech (segZ j t)) * (z j - (z0 j : ℂ))) =
        -(∑ j : Fin k, (segS t * ∏ i : Fin k, zf_near_csech (segZ i t)) *
          zf_near_ctanh (segZ j t) * (z j - (z0 j : ℂ))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmul := Finset.mul_prod_erase (univ : Finset (Fin k))
        (fun i => zf_near_csech (segZ i t)) (mem_univ j)
      rw [← hmul]
      ring
    rw [hsum_eq]
    rw [mul_add, mul_neg, Finset.mul_sum]
    have hterm : ∀ j : Fin k,
        1 / zf_near_csqrt1 (segS t * ∏ i : Fin k, zf_near_csech (segZ i t)) *
          ((segS t * ∏ i : Fin k, zf_near_csech (segZ i t)) *
            zf_near_ctanh (segZ j t) * (z j - (z0 j : ℂ))) =
        (segS t * ∏ i : Fin k, zf_near_csech (segZ i t)) /
          zf_near_csqrt1 (segS t * ∏ i : Fin k, zf_near_csech (segZ i t)) *
            zf_near_ctanh (segZ j t) * (z j - (z0 j : ℂ)) := fun j => by ring
    simp_rw [hterm]
    ring
  have hbound : ∀ t ∈ S,
      ‖g' t‖ ≤ 4 * ‖s - (s0 : ℂ)‖ + ∑ j : Fin k, zf_near_B s0 z0 γ j * ‖z j - (z0 j : ℂ)‖ := by
    intro t ht
    obtain ⟨hts, htz, hst⟩ := hseg_bounds t ht
    obtain ⟨hPnorm, hwdiff, hwKw⟩ := zf_near_w_pert hk hs00 hs02 hδs0 hδ0 hγ' hts htz
    have hcsqrt_ge := zf_near_norm_csqrt1_ge hwKw
    have h1 : ‖(∏ j : Fin k, zf_near_csech (segZ j t)) / zf_near_csqrt1 (segW t) *
        (s - (s0 : ℂ))‖ ≤ 4 * ‖s - (s0 : ℂ)‖ := by
      rw [norm_mul, norm_div]
      have hdiv : ‖∏ j : Fin k, zf_near_csech (segZ j t)‖ / ‖zf_near_csqrt1 (segW t)‖ ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
    have h2 : ∀ j : Fin k,
        ‖(segW t / zf_near_csqrt1 (segW t)) * zf_near_ctanh (segZ j t) * (z j - (z0 j : ℂ))‖ ≤
          zf_near_B s0 z0 γ j * ‖z j - (z0 j : ℂ)‖ := by
      intro j
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hratio_diff := zf_near_norm_div_csqrt1_sub_le hwKw hw0Kw
      have hratio_le : ‖segW t / zf_near_csqrt1 (segW t) -
          (w0 : ℂ) / zf_near_csqrt1 (w0 : ℂ)‖ ≤ 16 * δs + 256 * ((d : ℝ) + 1) * δ := by
        linarith
      have hstrip0 : (z0 j : ℂ) ∈ zf_near_stripHalf := by show |((z0 j : ℂ)).im| ≤ 1 / 2; simp
      have ht_diff : ‖zf_near_ctanh (segZ j t) - zf_near_ctanh (z0 j : ℂ)‖ ≤ 4 * δ :=
        (zf_near_norm_ctanh_sub_le (hst j) hstrip0).trans (by linarith [htz j])
      have ht0_norm : ‖zf_near_ctanh (z0 j : ℂ)‖ ≤ 1 := by
        rw [zf_near_ctanh_ofReal, Complex.norm_real, Real.norm_eq_abs,
          Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _),
          div_le_one (Real.cosh_pos _)]
        exact zf_near_abs_sinh_le_cosh _
      have ht_norm : ‖zf_near_ctanh (segZ j t)‖ ≤ 2 := by
        have := norm_le_norm_sub_add (zf_near_ctanh (segZ j t)) (zf_near_ctanh (z0 j : ℂ))
        nlinarith
      have hr0_norm : ‖(w0 : ℂ) / zf_near_csqrt1 (w0 : ℂ)‖ ≤ 1 := by
        rw [zf_near_csqrt1_ofReal, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos (Real.sqrt_pos.2 (by positivity)),
          div_le_one (Real.sqrt_pos.2 (by positivity))]
        exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
      set A := segW t / zf_near_csqrt1 (segW t)
      set A0 := (w0 : ℂ) / zf_near_csqrt1 (w0 : ℂ)
      set T := zf_near_ctanh (segZ j t)
      set T0 := zf_near_ctanh (z0 j : ℂ)
      have hAT : ‖A * T - A0 * T0‖ ≤ γ := by
        have e : A * T - A0 * T0 = (A - A0) * T + A0 * (T - T0) := by ring
        rw [e]
        calc ‖(A - A0) * T + A0 * (T - T0)‖
            ≤ ‖(A - A0) * T‖ + ‖A0 * (T - T0)‖ := norm_add_le _ _
          _ = ‖A - A0‖ * ‖T‖ + ‖A0‖ * ‖T - T0‖ := by rw [norm_mul, norm_mul]
          _ ≤ (16 * δs + 256 * ((d : ℝ) + 1) * δ) * 2 + 1 * (4 * δ) := by gcongr
          _ ≤ γ := by rw [hγdef]; nlinarith
      have hA0T0 : ‖A0 * T0‖ = |w0 / Real.sqrt (1 + w0 ^ 2) * Real.tanh (z0 j)| := by
        simp only [A0, T0, zf_near_csqrt1_ofReal, zf_near_ctanh_ofReal,
          ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
      have := norm_le_norm_sub_add (A * T) (A0 * T0)
      unfold zf_near_B; dsimp only
      linarith
    calc ‖g' t‖
        ≤ ‖(∏ j : Fin k, zf_near_csech (segZ j t)) / zf_near_csqrt1 (segW t) * (s - (s0 : ℂ))‖ +
          ‖∑ j : Fin k, (segW t / zf_near_csqrt1 (segW t)) * zf_near_ctanh (segZ j t) *
            (z j - (z0 j : ℂ))‖ := norm_sub_le _ _
      _ ≤ 4 * ‖s - (s0 : ℂ)‖ +
          ∑ j : Fin k, ‖(segW t / zf_near_csqrt1 (segW t)) * zf_near_ctanh (segZ j t) *
            (z j - (z0 j : ℂ))‖ := add_le_add h1 (norm_sum_le _ _)
      _ ≤ 4 * ‖s - (s0 : ℂ)‖ + ∑ j : Fin k, zf_near_B s0 z0 γ j * ‖z j - (z0 j : ℂ)‖ :=
          add_le_add le_rfl (Finset.sum_le_sum fun j _ => h2 j)
  have h0S : (0 : ℂ) ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have h1S : (1 : ℂ) ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound hSconv h0S h1S
  have hg1 : g 1 = zf_near_casinh (s * ∏ j : Fin k, zf_near_csech (z j)) := by
    simp [g, segW, segS, segZ]
  have hg0 : g 0 = (Real.arsinh w0 : ℂ) := by
    have hP0 : ∏ j : Fin k, zf_near_csech (z0 j : ℂ) =
        ((∏ j : Fin k, (Real.cosh (z0 j))⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun j _ => zf_near_csech_ofReal _
    simp only [g, segW, segS, segZ, zero_mul, add_zero, hP0, ← Complex.ofReal_mul,
      zf_near_casinh_ofReal]
    rfl
  rw [hg1, hg0, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

/-- Squared-weight contraction `(C5)` on non-initial rows (`k ≤ d`). -/
private lemma zf_near_sum_B_sq_le {d k : ℕ} (hd : 2 ≤ d) (hk : k ≤ d) {s0 γ : ℝ}
    (_hs00 : 0 ≤ s0) (hs0lam : s0 ^ 2 ≤ lamc d) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (z0 : Fin k → ℝ) :
    ∑ j : Fin k, zf_near_B s0 z0 γ j ^ 2 ≤ (d : ℝ)⁻¹ + 3 * (d : ℝ) * γ := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set w0 := s0 * ∏ i : Fin k, (Real.cosh (z0 i))⁻¹
  set lam := s0 ^ 2
  set p : Fin d → ℝ := fun i => if h : (i : ℕ) < k then Real.tanh (z0 ⟨i, h⟩) ^ 2 else 0
  have hp0 : ∀ i : Fin d, 0 ≤ p i := fun i => by
    dsimp only [p]; split_ifs <;> positivity
  have hp1 : ∀ i : Fin d, p i < 1 := fun i => by
    dsimp only [p]; split_ifs with hi
    · rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (sq_pos_of_pos (Real.cosh_pos _))]
      nlinarith [Real.cosh_sq_sub_sinh_sq (z0 ⟨i, hi⟩)]
    · norm_num
  have h1mp : ∀ x : ℝ, (1 - Real.tanh x ^ 2)⁻¹ = Real.cosh x ^ 2 := fun x => by
    have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hid := Real.cosh_sq_sub_sinh_sq x
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have : 1 - Real.sinh x ^ 2 / Real.cosh x ^ 2 = (Real.cosh x ^ 2)⁻¹ := by
      field_simp [hc]; linear_combination hid
    rw [this, inv_inv]
  have hU_eq : ∏ i : Fin d, (1 - p i)⁻¹ = ∏ j : Fin k, Real.cosh (z0 j) ^ 2 := by
    have hsplit : ∏ i : Fin d, (1 - p i)⁻¹ =
        ∏ i ∈ (univ : Finset (Fin d)).filter (fun i : Fin d => (i : ℕ) < k), (1 - p i)⁻¹ := by
      rw [← Finset.prod_filter_mul_prod_filter_not (univ : Finset (Fin d))
        (fun i : Fin d => (i : ℕ) < k)]
      have h1 : ∏ i ∈ (univ : Finset (Fin d)).filter (fun i : Fin d => ¬(i : ℕ) < k),
          (1 - p i)⁻¹ = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hn := (mem_filter.1 hi).2
          simp [p, hn]
      rw [h1, mul_one]
    rw [hsplit]
    refine Finset.prod_bij (fun (i : Fin d) hi => (⟨i.1, (mem_filter.1 hi).2⟩ : Fin k))
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨(⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin d), mem_filter.2 ⟨mem_univ _, j.2⟩, rfl⟩)
      (fun i hi => ?_)
    have hlt := (mem_filter.1 hi).2
    simp only [p, dif_pos hlt, h1mp]
  have hS_eq : ∑ i : Fin d, p i = ∑ j : Fin k, Real.tanh (z0 j) ^ 2 := by
    have hsplit : ∑ i : Fin d, p i =
        ∑ i ∈ (univ : Finset (Fin d)).filter (fun i : Fin d => (i : ℕ) < k), p i := by
      rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin d))
        (fun i : Fin d => (i : ℕ) < k)]
      have h1 : ∑ i ∈ (univ : Finset (Fin d)).filter (fun i : Fin d => ¬(i : ℕ) < k), p i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hn := (mem_filter.1 hi).2
          simp [p, hn]
      rw [h1, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun (i : Fin d) hi => (⟨i.1, (mem_filter.1 hi).2⟩ : Fin k))
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨(⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin d), mem_filter.2 ⟨mem_univ _, j.2⟩, rfl⟩)
      (fun i hi => ?_)
    have hlt := (mem_filter.1 hi).2
    simp only [p, dif_pos hlt]
  have hP_eq : w0 ^ 2 / (1 + w0 ^ 2) = lam / ((∏ i : Fin d, (1 - p i)⁻¹) + lam) := by
    rw [hU_eq]
    have hprod_pos : 0 < ∏ j : Fin k, Real.cosh (z0 j) ^ 2 :=
      Finset.prod_pos fun j _ => sq_pos_of_pos (Real.cosh_pos _)
    have hw2 : w0 ^ 2 = lam / (∏ j : Fin k, Real.cosh (z0 j) ^ 2) := by
      simp only [w0, lam, mul_pow, Finset.prod_pow, inv_pow, Finset.prod_inv_distrib,
        div_eq_mul_inv]
    rw [hw2]
    have hne : (∏ j : Fin k, Real.cosh (z0 j) ^ 2) ≠ 0 := hprod_pos.ne'
    have hden : (∏ j : Fin k, Real.cosh (z0 j) ^ 2) + lam ≠ 0 := by positivity
    field_simp [hne, hden]
  have hang := angular_contraction_le hd p hp0 hp1 (sq_nonneg s0) hs0lam
  rw [← hP_eq, hS_eq] at hang
  have hmain : w0 ^ 2 / (1 + w0 ^ 2) * ∑ j : Fin k, Real.tanh (z0 j) ^ 2 ≤ (d : ℝ)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hang (inv_nonneg.2 hdpos.le)
    rw [mul_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hdpos.ne', one_mul] at h1
    exact h1
  have hterm : ∀ j : Fin k, zf_near_B s0 z0 γ j ^ 2 ≤
      w0 ^ 2 / (1 + w0 ^ 2) * Real.tanh (z0 j) ^ 2 + 3 * γ := by
    intro j
    unfold zf_near_B; dsimp only
    set a := |w0 / Real.sqrt (1 + w0 ^ 2) * Real.tanh (z0 j)|
    have ha0 : 0 ≤ a := abs_nonneg _
    have ha1 : a ≤ 1 := by
      have hw : |w0 / Real.sqrt (1 + w0 ^ 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (by positivity)),
          div_le_one (Real.sqrt_pos.2 (by positivity))]
        exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
      have ht : |Real.tanh (z0 j)| ≤ 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _),
          div_le_one (Real.cosh_pos _)]
        exact zf_near_abs_sinh_le_cosh _
      rw [show a = |w0 / Real.sqrt (1 + w0 ^ 2)| * |Real.tanh (z0 j)| from abs_mul _ _]
      nlinarith [abs_nonneg (w0 / Real.sqrt (1 + w0 ^ 2)), abs_nonneg (Real.tanh (z0 j))]
    have hasq : a ^ 2 = w0 ^ 2 / (1 + w0 ^ 2) * Real.tanh (z0 j) ^ 2 := by
      rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  calc ∑ j : Fin k, zf_near_B s0 z0 γ j ^ 2
      ≤ ∑ j : Fin k, (w0 ^ 2 / (1 + w0 ^ 2) * Real.tanh (z0 j) ^ 2 + 3 * γ) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = w0 ^ 2 / (1 + w0 ^ 2) * (∑ j : Fin k, Real.tanh (z0 j) ^ 2) + (k : ℝ) * (3 * γ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (d : ℝ)⁻¹ + 3 * (d : ℝ) * γ := by
        have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
        nlinarith

end onestep

/-! ## Section 4: Ordered-deletion tree, unrolling, Cauchy–Schwarz, and path injection -/

section tree

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma zf_near_Zf_empty (H : SimpleGraph V) [DecidableRel H.Adj] {K : Type*} [Field K]
    (b : V → K) : SCGen.Zf H b ∅ = 1 := by
  unfold SCGen.Zf
  have h : indepSets H (∅ : Finset V) = {∅} := by
    ext I
    rw [SCGen.op_mem_indepSets, mem_singleton, subset_empty]
    exact ⟨fun h => h.1, fun h => ⟨h, by subst h; intro x hx; exact absurd hx (notMem_empty _)⟩⟩
  rw [h, sum_singleton, prod_empty]

private lemma zf_near_Zf_ofReal (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ)
    (R : Finset V) : SCGen.Zf H (fun v => (b v : ℂ)) R = ((SCGen.Zf H b R : ℝ) : ℂ) := by
  unfold SCGen.Zf; push_cast; rfl

private lemma zf_near_vacf_ofReal (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ)
    (R : Finset V) (v : V) :
    SCGen.vacf H (fun v => (b v : ℂ)) R v = ((SCGen.vacf H b R v : ℝ) : ℂ) := by
  unfold SCGen.vacf; rw [zf_near_Zf_ofReal, zf_near_Zf_ofReal]; push_cast; rfl

private lemma zf_near_sdiff_eq_mul_kids {H : SimpleGraph V} [DecidableRel H.Adj]
    {K : Type*} [Field K] (b : V → K) (T : Finset V) (hZ : ∀ R ⊆ T, SCGen.Zf H b R ≠ 0) :
    ∀ (l : List V) (R : Finset V), R ⊆ T →
      SCGen.Zf H b (R \ l.toFinset) =
        SCGen.Zf H b R * ((SCGen.kids R l).map (fun p => SCGen.vacf H b p.1 p.2)).prod
  | [], R, _ => by simp [SCGen.kids]
  | u :: l, R, hR => by
      have hRu : R.erase u ⊆ T := (erase_subset u R).trans hR
      have e : R \ (u :: l).toFinset = (R.erase u) \ l.toFinset := by
        ext x; simp only [mem_sdiff, List.toFinset_cons, mem_insert, List.mem_toFinset, mem_erase,
          not_or]; tauto
      rw [e, zf_near_sdiff_eq_mul_kids b T hZ l (R.erase u) hRu]
      simp only [SCGen.kids, List.map_cons, List.prod_cons]
      unfold SCGen.vacf
      have hR0 := hZ R hR
      field_simp [hR0]

private lemma zf_near_Zf_eq_mul_one_add {H : SimpleGraph V} [DecidableRel H.Adj]
    {K : Type*} [Field K] (b : V → K) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) {R : Finset V} {v : V} (hv : v ∈ R)
    (hZ : ∀ R' ⊆ R.erase v, SCGen.Zf H b R' ≠ 0) :
    SCGen.Zf H b R = SCGen.Zf H b (R.erase v) *
      (1 + b v * ((SCGen.kids (R.erase v) (ord R v)).map
        (fun p => SCGen.vacf H b p.1 p.2)).prod) := by
  rw [SCGen.Zf_delete b hv]
  have h1 := zf_near_sdiff_eq_mul_kids b (R.erase v) hZ (ord R v) (R.erase v) (subset_refl _)
  rw [SCGen.sdiff_ord_eq_delN hord R v] at h1
  rw [h1]
  ring

private lemma zf_near_kids_map_snd : ∀ (R : Finset V) (l : List V),
    (SCGen.kids R l).map Prod.snd = l
  | _, [] => rfl
  | R, u :: l => by simp [SCGen.kids, zf_near_kids_map_snd]

private lemma zf_near_kids_nodup {R : Finset V} {l : List V} (hnd : l.Nodup) :
    (SCGen.kids R l).Nodup :=
  List.Nodup.of_map Prod.snd (by rwa [zf_near_kids_map_snd])

private lemma zf_near_kids_snd_inj {R : Finset V} {l : List V} (hnd : l.Nodup)
    {p₁ p₂ : Finset V × V} (h1 : p₁ ∈ SCGen.kids R l) (h2 : p₂ ∈ SCGen.kids R l)
    (hsnd : p₁.2 = p₂.2) : p₁ = p₂ := by
  induction l generalizing R with
  | nil => simp [SCGen.kids] at h1
  | cons u l ih =>
    simp only [SCGen.kids, List.mem_cons] at h1 h2
    obtain ⟨hu, hnd'⟩ := List.nodup_cons.1 hnd
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · rfl
    · exfalso; dsimp only at hsnd; rw [hsnd] at hu; exact hu (SCGen.mem_kids h2).2
    · exfalso; dsimp only at hsnd; rw [← hsnd] at hu; exact hu (SCGen.mem_kids h1).2
    · exact ih hnd' h1 h2

private lemma zf_near_kids_deg_le {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1) {R : Finset V} {v : V}
    {p : Finset V × V} (hp : p ∈ SCGen.kids (R.erase v) (ord R v)) :
    (ord p.1 p.2).length ≤ d := by
  obtain ⟨hsub, hmem⟩ := SCGen.mem_kids hp
  have hadj : H.Adj v p.2 := (((hord R v).2 p.2).1 hmem).2.2
  have hv : v ∉ p.1 := fun h => (mem_erase.1 (hsub h)).1 rfl
  rw [← List.toFinset_card_of_nodup (hord p.1 p.2).1]
  have hs : (ord p.1 p.2).toFinset ⊆ (H.neighborFinset p.2).erase v := by
    intro x hx
    rw [List.mem_toFinset, (hord p.1 p.2).2 x] at hx
    exact mem_erase.2 ⟨fun h => hv (h ▸ hx.1), (H.mem_neighborFinset _ _).2 hx.2.2⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem ((H.mem_neighborFinset _ _).2 hadj.symm),
    H.card_neighborFinset_eq_degree] at hc
  have := hdeg p.2
  omega

private lemma zf_near_ord_len_le {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1) (R : Finset V) (v : V) :
    (ord R v).length ≤ d + 1 := by
  rw [← List.toFinset_card_of_nodup (hord R v).1]
  have hs : (ord R v).toFinset ⊆ H.neighborFinset v := by
    intro x hx
    rw [List.mem_toFinset, (hord R v).2 x] at hx
    exact (H.mem_neighborFinset _ _).2 hx.2.2
  exact (card_le_card hs).trans (by rw [H.card_neighborFinset_eq_degree]; exact hdeg v)

/-- Complex ordered-recursion angle `z_cx(R, v)` defined by recursion on `R.card`. -/
private def zf_near_zCx (ord : Finset V → V → List V) (s : V → ℂ) (R : Finset V) (v : V) : ℂ :=
  if hv : v ∈ R then
    let ks := SCGen.kids (R.erase v) (ord R v)
    zf_near_casinh (s v * (ks.attach.map (fun ⟨p, hp⟩ =>
      have : p.1.card < R.card :=
        lt_of_le_of_lt (card_le_card (SCGen.mem_kids hp).1) (card_erase_lt_of_mem hv)
      zf_near_csech (zf_near_zCx ord s p.1 p.2))).prod)
  else 0
termination_by R.card

private lemma zf_near_list_map_attach {α β : Type*} (L : List α) (f : α → β)
    (g : {x // x ∈ L} → β) (h : ∀ x, g x = f x.1) :
    L.attach.map g = L.map f := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [h]

private lemma zf_near_zCx_eq (ord : Finset V → V → List V) (s : V → ℂ) {R : Finset V} {v : V}
    (hv : v ∈ R) :
    zf_near_zCx ord s R v =
      zf_near_casinh (s v * ((SCGen.kids (R.erase v) (ord R v)).map
        (fun p => zf_near_csech (zf_near_zCx ord s p.1 p.2))).prod) := by
  rw [zf_near_zCx, dif_pos hv]
  dsimp only
  apply congrArg zf_near_casinh
  apply congrArg (s v * ·)
  apply congrArg List.prod
  exact zf_near_list_map_attach (SCGen.kids (R.erase v) (ord R v))
    (fun p => zf_near_csech (zf_near_zCx ord s p.1 p.2)) _ fun ⟨_, _⟩ => rfl

/-- Real ordered-recursion angle `z_real(R, v)` defined by recursion on `R.card`. -/
private def zf_near_zReal (ord : Finset V → V → List V) (s0 : V → ℝ) (R : Finset V) (v : V) : ℝ :=
  if hv : v ∈ R then
    let ks := SCGen.kids (R.erase v) (ord R v)
    Real.arsinh (s0 v * (ks.attach.map (fun ⟨p, hp⟩ =>
      have : p.1.card < R.card :=
        lt_of_le_of_lt (card_le_card (SCGen.mem_kids hp).1) (card_erase_lt_of_mem hv)
      (Real.cosh (zf_near_zReal ord s0 p.1 p.2))⁻¹)).prod)
  else 0
termination_by R.card

private lemma zf_near_zReal_eq (ord : Finset V → V → List V) (s0 : V → ℝ) {R : Finset V} {v : V}
    (hv : v ∈ R) :
    zf_near_zReal ord s0 R v =
      Real.arsinh (s0 v * ((SCGen.kids (R.erase v) (ord R v)).map
        (fun p => (Real.cosh (zf_near_zReal ord s0 p.1 p.2))⁻¹)).prod) := by
  rw [zf_near_zReal, dif_pos hv]
  dsimp only
  apply congrArg Real.arsinh
  apply congrArg (s0 v * ·)
  apply congrArg List.prod
  exact zf_near_list_map_attach (SCGen.kids (R.erase v) (ord R v))
    (fun p => (Real.cosh (zf_near_zReal ord s0 p.1 p.2))⁻¹) _ fun ⟨_, _⟩ => rfl

private lemma zf_near_list_prod_sq {α : Type*} {K : Type*} [CommMonoid K]
    (L : List α) (f : α → K) :
    (L.map (fun a => f a ^ 2)).prod = (L.map f).prod ^ 2 := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, mul_pow]

private lemma zf_near_vacf_real_eq_cosh_inv_sq {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {b0 : V → ℝ} (hb0 : ∀ v, 0 ≤ b0 v) :
    ∀ (n : ℕ) (R : Finset V), R.card ≤ n → ∀ v ∈ R,
      SCGen.vacf H b0 R v = ((Real.cosh (zf_near_zReal ord (fun u => Real.sqrt (b0 u)) R v))⁻¹) ^ 2
  | 0, R, hR, v, hv => by
      have : R = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero hR)
      subst this; exact absurd hv (notMem_empty _)
  | n + 1, R, hR, v, hv => by
      have hZ : ∀ R' ⊆ R, SCGen.Zf H b0 R' ≠ 0 :=
        fun R' _ => (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 R')).ne'
      have hrec := SCGen.op_rec (G := H) b0 hv (ord R v) (SCGen.sdiff_ord_eq_delN hord R v) hZ
      have hkids : ((SCGen.kids (R.erase v) (ord R v)).map (fun p => SCGen.vacf H b0 p.1 p.2)).prod =
          ((SCGen.kids (R.erase v) (ord R v)).map
            (fun p => ((Real.cosh (zf_near_zReal ord (fun u => Real.sqrt (b0 u)) p.1 p.2))⁻¹) ^ 2)).prod := by
        congr 1
        refine List.map_congr_left fun p hp => ?_
        have hsub : p.1 ⊆ R.erase v := (SCGen.mem_kids hp).1
        have hcard : p.1.card ≤ n := by
          have := card_le_card hsub
          have := card_erase_lt_of_mem hv
          omega
        have hmem : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
            have := ((hord R v).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
          (hord R v).1 hp
        exact zf_near_vacf_real_eq_cosh_inv_sq hord hb0 n p.1 hcard p.2 hmem
      rw [hkids, zf_near_list_prod_sq] at hrec
      set P := ((SCGen.kids (R.erase v) (ord R v)).map
        (fun p => (Real.cosh (zf_near_zReal ord (fun u => Real.sqrt (b0 u)) p.1 p.2))⁻¹)).prod
      have h1 : 1 / SCGen.vacf H b0 R v = Real.cosh (zf_near_zReal ord (fun u => Real.sqrt (b0 u)) R v) ^ 2 := by
        rw [hrec, zf_near_zReal_eq ord _ hv, Real.cosh_arsinh,
          Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (hb0 v)]
      have hc0 : Real.cosh (zf_near_zReal ord (fun u => Real.sqrt (b0 u)) R v) ^ 2 ≠ 0 :=
        (sq_pos_of_pos (Real.cosh_pos _)).ne'
      have hvac0 : SCGen.vacf H b0 R v ≠ 0 := by
        intro h0; rw [h0, div_zero] at h1; exact hc0 h1.symm
      rw [inv_pow]
      have := congrArg Inv.inv h1
      simpa [one_div] using this

/-- Real edge weight `B(R', u, p)` for the tree unrolling. -/
private def zf_near_edgeB (ord : Finset V → V → List V) (s0 : V → ℝ) (γ : ℝ)
    (R : Finset V) (u : V) (p : Finset V × V) : ℝ :=
  let ks := SCGen.kids (R.erase u) (ord R u)
  let w0 := s0 u * (ks.map (fun q => (Real.cosh (zf_near_zReal ord s0 q.1 q.2))⁻¹)).prod
  |w0 / Real.sqrt (1 + w0 ^ 2) * Real.tanh (zf_near_zReal ord s0 p.1 p.2)| + γ

private lemma zf_near_edgeB_nonneg (ord : Finset V → V → List V) (s0 : V → ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (R : Finset V) (u : V) (p : Finset V × V) :
    0 ≤ zf_near_edgeB ord s0 γ R u p := by
  unfold zf_near_edgeB; positivity

/-- Depth-`l` error contribution `W(l, R, u)` from sources in `Ch`. -/
private def zf_near_Wdepth (ord : Finset V → V → List V) (s0 : V → ℝ) (γ srcVal : ℝ)
    (Ch : Finset V) : ℕ → Finset V → V → ℝ
  | 0, _, u => if u ∈ Ch then srcVal else 0
  | l + 1, R, u =>
      ((SCGen.kids (R.erase u) (ord R u)).map
        (fun p => zf_near_edgeB ord s0 γ R u p *
          zf_near_Wdepth ord s0 γ srcVal Ch l p.1 p.2)).sum

/-- Depth-`l` descent-path count `N(l, R, u)` ending in `Ch`. -/
private def zf_near_Npaths (ord : Finset V → V → List V) (Ch : Finset V) :
    ℕ → Finset V → V → ℝ
  | 0, _, u => if u ∈ Ch then 1 else 0
  | l + 1, R, u =>
      ((SCGen.kids (R.erase u) (ord R u)).map (fun p => zf_near_Npaths ord Ch l p.1 p.2)).sum

private lemma zf_near_Wdepth_nonneg (ord : Finset V → V → List V) (s0 : V → ℝ) {γ srcVal : ℝ}
    (hγ : 0 ≤ γ) (hsrc : 0 ≤ srcVal) (Ch : Finset V) :
    ∀ l R u, 0 ≤ zf_near_Wdepth ord s0 γ srcVal Ch l R u
  | 0, _, u => by unfold zf_near_Wdepth; split_ifs <;> linarith
  | l + 1, R, u => by
      unfold zf_near_Wdepth
      exact List.sum_nonneg fun x hx => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
        exact mul_nonneg (zf_near_edgeB_nonneg ord s0 hγ R u p)
          (zf_near_Wdepth_nonneg ord s0 hγ hsrc Ch l p.1 p.2)

private lemma zf_near_Npaths_nonneg (ord : Finset V → V → List V) (Ch : Finset V) :
    ∀ l R u, 0 ≤ zf_near_Npaths ord Ch l R u
  | 0, _, u => by unfold zf_near_Npaths; split_ifs <;> norm_num
  | l + 1, R, u => by
      unfold zf_near_Npaths
      exact List.sum_nonneg fun x hx => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
        exact zf_near_Npaths_nonneg ord Ch l p.1 p.2

private lemma zf_near_list_sum_fin {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    simpa using Fin.sum_univ_succ (f := fun i : Fin (L.length + 1) => f (a :: L)[i])

private lemma zf_near_list_prod_fin {α : Type*} {K : Type*} [CommMonoid K] (L : List α)
    (f : α → K) : (L.map f).prod = ∏ i : Fin L.length, f L[i] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih]
    symm
    simpa using Fin.prod_univ_succ (f := fun i : Fin (L.length + 1) => f (a :: L)[i])

private lemma zf_near_list_cs {α : Type*} (L : List α) (a b : α → ℝ) :
    ((L.map (fun x => a x * b x)).sum) ^ 2 ≤
      (L.map (fun x => a x ^ 2)).sum * (L.map (fun x => b x ^ 2)).sum := by
  rw [zf_near_list_sum_fin, zf_near_list_sum_fin, zf_near_list_sum_fin]
  exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun i : Fin L.length => a L[i])
    (fun i : Fin L.length => b L[i])

private lemma zf_near_err_le_sum_Wdepth {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (s0 : V → ℝ) {γ srcVal : ℝ} (hγ : 0 ≤ γ) (hsrc : 0 ≤ srcVal) (Ch : Finset V)
    (err : Finset V → V → ℝ) (R0 : Finset V)
    (hstep : ∀ R' ⊆ R0, ∀ u ∈ R', (ord R' u).length ≤ d →
      err R' u ≤ (if u ∈ Ch then srcVal else 0) +
        ((SCGen.kids (R'.erase u) (ord R' u)).map
          (fun p => zf_near_edgeB ord s0 γ R' u p * err p.1 p.2)).sum) :
    ∀ (m : ℕ) (R' : Finset V), R' ⊆ R0 → R'.card ≤ m → ∀ u ∈ R', (ord R' u).length ≤ d →
      err R' u ≤ ∑ l ∈ range R'.card, zf_near_Wdepth ord s0 γ srcVal Ch l R' u
  | 0, R', _, hcard, u, hu, _ => by
      have : R' = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
      subst this; exact absurd hu (notMem_empty _)
  | m + 1, R', hsub, hcard, u, hu, hlen => by
      have hpos : 0 < R'.card := card_pos.2 ⟨u, hu⟩
      obtain ⟨c, hc⟩ : ∃ c, R'.card = c + 1 := ⟨R'.card - 1, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      have h1 := hstep R' hsub u hu hlen
      have hkids : ((SCGen.kids (R'.erase u) (ord R' u)).map
          (fun p => zf_near_edgeB ord s0 γ R' u p * err p.1 p.2)).sum ≤
          ((SCGen.kids (R'.erase u) (ord R' u)).map
            (fun p => zf_near_edgeB ord s0 γ R' u p *
              ∑ l ∈ range c, zf_near_Wdepth ord s0 γ srcVal Ch l p.1 p.2)).sum := by
        rw [zf_near_list_sum_fin, zf_near_list_sum_fin]
        refine Finset.sum_le_sum fun i _ => ?_
        set p := (SCGen.kids (R'.erase u) (ord R' u))[i]
        have hp : p ∈ SCGen.kids (R'.erase u) (ord R' u) := List.getElem_mem _
        have hp_sub : p.1 ⊆ R'.erase u := (SCGen.mem_kids hp).1
        have hp_R0 : p.1 ⊆ R0 := (hp_sub.trans (erase_subset u R')).trans hsub
        have hp_card_c : p.1.card ≤ c := by
          have := card_le_card hp_sub
          rw [card_erase_of_mem hu] at this; omega
        have hp_card_m : p.1.card ≤ m := by omega
        have hp_mem : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
            have := ((hord R' u).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
          (hord R' u).1 hp
        have hp_deg : (ord p.1 p.2).length ≤ d := zf_near_kids_deg_le hord hdeg hp
        have hih := zf_near_err_le_sum_Wdepth hord hdeg s0 hγ hsrc Ch err R0 hstep
          m p.1 hp_R0 hp_card_m p.2 hp_mem hp_deg
        have hmono : ∑ l ∈ range p.1.card, zf_near_Wdepth ord s0 γ srcVal Ch l p.1 p.2 ≤
            ∑ l ∈ range c, zf_near_Wdepth ord s0 γ srcVal Ch l p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp_card_c)
            fun l _ _ => zf_near_Wdepth_nonneg ord s0 hγ hsrc Ch l p.1 p.2
        exact mul_le_mul_of_nonneg_left (hih.trans hmono)
          (zf_near_edgeB_nonneg ord s0 hγ R' u p)
      have hswap : ((SCGen.kids (R'.erase u) (ord R' u)).map
          (fun p => zf_near_edgeB ord s0 γ R' u p *
            ∑ l ∈ range c, zf_near_Wdepth ord s0 γ srcVal Ch l p.1 p.2)).sum =
          ∑ l ∈ range c, zf_near_Wdepth ord s0 γ srcVal Ch (l + 1) R' u := by
        rw [zf_near_list_sum_fin]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        change _ = ((SCGen.kids (R'.erase u) (ord R' u)).map
          (fun p => zf_near_edgeB ord s0 γ R' u p *
            zf_near_Wdepth ord s0 γ srcVal Ch l p.1 p.2)).sum
        rw [zf_near_list_sum_fin]
      rw [hc, Finset.sum_range_succ']
      have h0 : zf_near_Wdepth ord s0 γ srcVal Ch 0 R' u = if u ∈ Ch then srcVal else 0 := rfl
      linarith

private lemma zf_near_Wdepth_sq_le {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (s0 : V → ℝ) {γ srcVal q : ℝ} (hγ : 0 ≤ γ) (hsrc : 0 ≤ srcVal) (hq : 0 ≤ q) (Ch : Finset V)
    (hBsq : ∀ R' u, (ord R' u).length ≤ d →
      ((SCGen.kids (R'.erase u) (ord R' u)).map (fun p => zf_near_edgeB ord s0 γ R' u p ^ 2)).sum ≤ q) :
    ∀ (l : ℕ) (R' : Finset V) (u : V), (ord R' u).length ≤ d →
      zf_near_Wdepth ord s0 γ srcVal Ch l R' u ^ 2 ≤
        srcVal ^ 2 * q ^ l * zf_near_Npaths ord Ch l R' u
  | 0, _, u, _ => by
      unfold zf_near_Wdepth zf_near_Npaths
      split_ifs <;> simp
  | l + 1, R', u, hlen => by
      unfold zf_near_Wdepth zf_near_Npaths
      set ks := SCGen.kids (R'.erase u) (ord R' u)
      have hcs := zf_near_list_cs ks
        (fun p => zf_near_edgeB ord s0 γ R' u p)
        (fun p => zf_near_Wdepth ord s0 γ srcVal Ch l p.1 p.2)
      have hB := hBsq R' u hlen
      have hW : (ks.map (fun p => zf_near_Wdepth ord s0 γ srcVal Ch l p.1 p.2 ^ 2)).sum ≤
          srcVal ^ 2 * q ^ l * (ks.map (fun p => zf_near_Npaths ord Ch l p.1 p.2)).sum := by
        rw [zf_near_list_sum_fin, zf_near_list_sum_fin, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hp : ks[i] ∈ ks := List.getElem_mem _
        exact zf_near_Wdepth_sq_le hord hdeg s0 hγ hsrc hq Ch hBsq l ks[i].1 ks[i].2
          (zf_near_kids_deg_le hord hdeg hp)
      have hnn1 : 0 ≤ (ks.map (fun p => zf_near_Wdepth ord s0 γ srcVal Ch l p.1 p.2 ^ 2)).sum :=
        List.sum_nonneg fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact sq_nonneg _
      have hnn2 : 0 ≤ (ks.map (fun p => zf_near_edgeB ord s0 γ R' u p ^ 2)).sum :=
        List.sum_nonneg fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact sq_nonneg _
      calc ((ks.map (fun p => zf_near_edgeB ord s0 γ R' u p *
              zf_near_Wdepth ord s0 γ srcVal Ch l p.1 p.2)).sum) ^ 2
          ≤ (ks.map (fun p => zf_near_edgeB ord s0 γ R' u p ^ 2)).sum *
              (ks.map (fun p => zf_near_Wdepth ord s0 γ srcVal Ch l p.1 p.2 ^ 2)).sum := hcs
        _ ≤ q * (srcVal ^ 2 * q ^ l * (ks.map (fun p => zf_near_Npaths ord Ch l p.1 p.2)).sum) :=
            mul_le_mul hB hW hnn1 hq
        _ = srcVal ^ 2 * q ^ (l + 1) * (ks.map (fun p => zf_near_Npaths ord Ch l p.1 p.2)).sum := by
            rw [pow_succ]; ring

/-! ### Path-counting injection into `Walks.greenLen` -/

private lemma zf_near_walk_ext_support {G : SimpleGraph V} :
    ∀ {u v : V} {p q : G.Walk u v}, p.support = q.support → p = q
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ _, h => by simp at h
  | _, _, .cons _ _, .nil, h => by simp at h
  | _, _, .cons (v := v₁) h₁ p₁, .cons (v := v₂) h₂ p₂, h => by
      simp only [Walk.support_cons, List.cons.injEq] at h
      have hv : v₁ = v₂ := by
        have heq := congrArg List.head? h.2
        rw [← Walk.cons_tail_support p₁, ← Walk.cons_tail_support p₂] at heq
        simp only [List.head?_cons, Option.some.injEq] at heq
        exact heq
      subst hv
      congr 1
      exact zf_near_walk_ext_support h.2

private lemma zf_near_walk_support_subset_restr {H : SimpleGraph V} {S : Finset V} :
    ∀ {a b : V} (w : (SCClkRows.restr H S).Walk a b), a ∈ S → ∀ z ∈ w.support, z ∈ S
  | a, _, .nil, ha, z, hz => by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | _, _, .cons hadj q, _, z, hz => by
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hadj.2.1
      · exact zf_near_walk_support_subset_restr q hadj.2.2 z hz

private lemma zf_near_restr_mono {H : SimpleGraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    SCClkRows.restr H S₁ ≤ SCClkRows.restr H S₂ :=
  fun _ _ hadj => ⟨hadj.1, h hadj.2.1, h hadj.2.2⟩

private def zf_near_pathCard (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ) (u i : V) : ℕ :=
  ((univ : Finset (G.Path u i)).filter (fun p => p.1.length = l)).card

private lemma zf_near_pathCard_mono {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) (l : ℕ) (u i : V) :
    zf_near_pathCard G₁ l u i ≤ zf_near_pathCard G₂ l u i := by
  unfold zf_near_pathCard
  refine card_le_card_of_injOn (fun p => ⟨p.1.mapLe h, p.2.mapLe h⟩) (fun p hp => ?_)
    (fun p₁ _ p₂ _ heq => ?_)
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
    rw [Walk.length_mapLe, hp]
  · apply Subtype.ext
    apply zf_near_walk_ext_support
    have hsup := congrArg (fun r : G₂.Path u i => r.1.support) heq
    simpa only [Walk.support_mapLe_eq_support] using hsup

private def zf_near_liftPath {H : SimpleGraph V} {R S : Finset V} {u w i : V}
    (hu : u ∈ R) (hsub : S ⊆ R.erase u) (hw : w ∈ S) (hadjH : H.Adj u w)
    (q : (SCClkRows.restr H S).Path w i) : (SCClkRows.restr H R).Path u i :=
  ⟨Walk.cons ⟨hadjH, hu, (hsub.trans (erase_subset u R)) hw⟩
      (q.1.mapLe (zf_near_restr_mono (hsub.trans (erase_subset u R)))),
    (Walk.cons_isPath_iff _ _).2 ⟨q.2.mapLe _, by
      rw [Walk.support_mapLe_eq_support]
      intro huq
      exact (mem_erase.1 (hsub (zf_near_walk_support_subset_restr q.1 hw u huq))).1 rfl⟩⟩

private lemma zf_near_liftPath_support {H : SimpleGraph V} {R S : Finset V} {u w i : V}
    (hu : u ∈ R) (hsub : S ⊆ R.erase u) (hw : w ∈ S) (hadjH : H.Adj u w)
    (q : (SCClkRows.restr H S).Path w i) :
    (zf_near_liftPath hu hsub hw hadjH q).1.support = u :: q.1.support :=
  (Walk.support_cons _ _).trans (congrArg (u :: ·) (Walk.support_mapLe_eq_support _ q.1))

private lemma zf_near_liftPath_length {H : SimpleGraph V} {R S : Finset V} {u w i : V}
    (hu : u ∈ R) (hsub : S ⊆ R.erase u) (hw : w ∈ S) (hadjH : H.Adj u w)
    (q : (SCClkRows.restr H S).Path w i) :
    (zf_near_liftPath hu hsub hw hadjH q).1.length = q.1.length + 1 :=
  (Walk.length_cons _ _).trans (congrArg (· + 1) (Walk.length_mapLe _ q.1))

private lemma zf_near_kids_pathCard_le {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (l : ℕ) {R : Finset V} {u : V} (hu : u ∈ R) (i : V) :
    ((SCGen.kids (R.erase u) (ord R u)).map
      (fun p => zf_near_pathCard (SCClkRows.restr H p.1) l p.2 i)).sum ≤
      zf_near_pathCard (SCClkRows.restr H R) (l + 1) u i := by
  classical
  set ks := SCGen.kids (R.erase u) (ord R u)
  have hnd : ks.Nodup := zf_near_kids_nodup (hord R u).1
  rw [← List.sum_toFinset _ hnd]
  have hp_sub : ∀ {p : Finset V × V}, p ∈ ks.toFinset → p.1 ⊆ R.erase u :=
    fun hp => (SCGen.mem_kids (List.mem_toFinset.1 hp)).1
  have hp_mem : ∀ {p : Finset V × V}, p ∈ ks.toFinset → p.2 ∈ p.1 := fun hp =>
    SCGen.kids_root_mem (fun x hx => by
      have := ((hord R u).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
      (hord R u).1 (List.mem_toFinset.1 hp)
  have hp_adj : ∀ {p : Finset V × V}, p ∈ ks.toFinset → H.Adj u p.2 := fun hp =>
    (((hord R u).2 _).1 (SCGen.mem_kids (List.mem_toFinset.1 hp)).2).2.2
  let img : Finset V × V → Finset ((SCClkRows.restr H R).Path u i) := fun p =>
    if hp : p ∈ ks.toFinset then
      ((univ : Finset ((SCClkRows.restr H p.1).Path p.2 i)).filter (fun q => q.1.length = l)).image
        (zf_near_liftPath hu (hp_sub hp) (hp_mem hp) (hp_adj hp))
    else ∅
  have hcard : ∀ p ∈ ks.toFinset,
      zf_near_pathCard (SCClkRows.restr H p.1) l p.2 i = (img p).card := by
    intro p hp
    simp only [img, dif_pos hp, zf_near_pathCard]
    symm
    refine card_image_of_injective _ fun q₁ q₂ heq => ?_
    apply Subtype.ext
    apply zf_near_walk_ext_support
    have hsup := congrArg (fun r : (SCClkRows.restr H R).Path u i => r.1.support) heq
    rw [zf_near_liftPath_support, zf_near_liftPath_support] at hsup
    exact (List.cons.inj hsup).2
  have hdisj : (ks.toFinset : Set (Finset V × V)).PairwiseDisjoint img := by
    intro p₁ hp₁ p₂ hp₂ hne
    show Disjoint (img p₁) (img p₂)
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [img, dif_pos (mem_coe.1 hp₁), dif_pos (mem_coe.1 hp₂), mem_image] at hr₁ hr₂
    obtain ⟨q₁, -, rfl⟩ := hr₁
    obtain ⟨q₂, -, hEq⟩ := hr₂
    have hsup := congrArg (fun w : (SCClkRows.restr H R).Path u i => w.1.support) hEq
    rw [zf_near_liftPath_support, zf_near_liftPath_support] at hsup
    have hsup2 : q₂.1.support = q₁.1.support := (List.cons.inj hsup).2
    have hsnd : p₂.2 = p₁.2 := by
      have heq' := congrArg List.head? hsup2
      rw [← Walk.cons_tail_support q₂.1, ← Walk.cons_tail_support q₁.1] at heq'
      simp only [List.head?_cons, Option.some.injEq] at heq'
      exact heq'
    exact hne (zf_near_kids_snd_inj (hord R u).1 (List.mem_toFinset.1 (mem_coe.1 hp₁))
      (List.mem_toFinset.1 (mem_coe.1 hp₂)) hsnd.symm)
  have hsub : ks.toFinset.biUnion img ⊆
      (univ : Finset ((SCClkRows.restr H R).Path u i)).filter (fun r => r.1.length = l + 1) := by
    intro r hr
    obtain ⟨p, hp, hrp⟩ := mem_biUnion.1 hr
    simp only [img, dif_pos hp, mem_image, mem_filter, mem_univ, true_and] at hrp
    obtain ⟨q, hql, rfl⟩ := hrp
    simp only [mem_filter, mem_univ, true_and, zf_near_liftPath_length, hql]
  calc ∑ p ∈ ks.toFinset, zf_near_pathCard (SCClkRows.restr H p.1) l p.2 i
      = ∑ p ∈ ks.toFinset, (img p).card := Finset.sum_congr rfl hcard
    _ = (ks.toFinset.biUnion img).card := (card_biUnion hdisj).symm
    _ ≤ zf_near_pathCard (SCClkRows.restr H R) (l + 1) u i := card_le_card hsub

private lemma zf_near_list_sum_nat_cast {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map (fun a => (f a : ℝ))).sum = ((L.map f).sum : ℝ) := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

private lemma zf_near_Npaths_le_pathCard {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) (Ch : Finset V) :
    ∀ (l : ℕ) (R : Finset V) (u : V), u ∈ R →
      zf_near_Npaths ord Ch l R u ≤
        ∑ i ∈ Ch, (zf_near_pathCard (SCClkRows.restr H R) l u i : ℝ)
  | 0, R, u, _ => by
      unfold zf_near_Npaths
      split_ifs with huCh
      · have h1 : (1 : ℝ) ≤ (zf_near_pathCard (SCClkRows.restr H R) 0 u u : ℝ) := by
          unfold zf_near_pathCard
          have hmem : Path.nil ∈ (univ : Finset ((SCClkRows.restr H R).Path u u)).filter
              (fun p => p.1.length = 0) := by simp
          exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
        exact h1.trans (Finset.single_le_sum (fun i _ => Nat.cast_nonneg _) huCh)
      · exact Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  | l + 1, R, u, hu => by
      unfold zf_near_Npaths
      set ks := SCGen.kids (R.erase u) (ord R u)
      have h1 : (ks.map (fun p => zf_near_Npaths ord Ch l p.1 p.2)).sum ≤
          (ks.map (fun p => ∑ i ∈ Ch, (zf_near_pathCard (SCClkRows.restr H p.1) l p.2 i : ℝ))).sum := by
        rw [zf_near_list_sum_fin, zf_near_list_sum_fin]
        refine Finset.sum_le_sum fun j _ => ?_
        have hp : ks[j] ∈ ks := List.getElem_mem _
        have hmem : ks[j].2 ∈ ks[j].1 := SCGen.kids_root_mem (fun x hx => by
            have := ((hord R u).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord R u).1 hp
        exact zf_near_Npaths_le_pathCard hord Ch l ks[j].1 ks[j].2 hmem
      have hswap : (ks.map (fun p => ∑ i ∈ Ch, (zf_near_pathCard (SCClkRows.restr H p.1) l p.2 i : ℝ))).sum =
          ∑ i ∈ Ch, ((ks.map (fun p => zf_near_pathCard (SCClkRows.restr H p.1) l p.2 i)).sum : ℝ) := by
        rw [zf_near_list_sum_fin, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← zf_near_list_sum_fin (L := ks)
          (f := fun p : Finset V × V => (zf_near_pathCard (SCClkRows.restr H p.1) l p.2 i : ℝ)),
          zf_near_list_sum_nat_cast]
      refine h1.trans (hswap.le.trans (Finset.sum_le_sum fun i _ => ?_))
      exact_mod_cast zf_near_kids_pathCard_le hord l hu i

private lemma zf_near_greenLen_eq (G : SimpleGraph V) [DecidableRel G.Adj] (d l : ℕ) (u i : V) :
    Walks.greenLen G d l u i = ((d : ℝ)⁻¹) ^ l * (zf_near_pathCard G l u i : ℝ) := by
  unfold Walks.greenLen zf_near_pathCard
  rw [Finset.sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]),
    Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma zf_near_inv_d_pow_mul_Npaths_le {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {X Ch T R : Finset V} (hChX : Ch ⊆ X) (hRT : R ⊆ T) (d l : ℕ) {u : V} (hu : u ∈ R) :
    ((d : ℝ)⁻¹) ^ l * zf_near_Npaths ord Ch l R u ≤
      ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l u i := by
  have hdi0 : 0 ≤ ((d : ℝ)⁻¹) ^ l := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  calc ((d : ℝ)⁻¹) ^ l * zf_near_Npaths ord Ch l R u
      ≤ ((d : ℝ)⁻¹) ^ l * ∑ i ∈ Ch, (zf_near_pathCard (SCClkRows.restr H R) l u i : ℝ) :=
        mul_le_mul_of_nonneg_left (zf_near_Npaths_le_pathCard hord Ch l R u hu) hdi0
    _ = ∑ i ∈ Ch, ((d : ℝ)⁻¹) ^ l * (zf_near_pathCard (SCClkRows.restr H R) l u i : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Ch, ((d : ℝ)⁻¹) ^ l * (zf_near_pathCard (SCClkRows.restr H T) l u i : ℝ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Nat.cast_le.2 (zf_near_pathCard_mono (zf_near_restr_mono hRT) l u i)) hdi0
    _ = ∑ i ∈ Ch, Walks.greenLen (SCClkRows.restr H T) d l u i :=
        Finset.sum_congr rfl fun i _ => (zf_near_greenLen_eq _ d l u i).symm
    _ ≤ ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l u i :=
        Finset.sum_le_sum_of_subset_of_nonneg hChX fun i _ _ => by
          rw [zf_near_greenLen_eq]; positivity

end tree

/-! ## Section 5: Strong induction and proof of `zf_near` -/

section main

private lemma zf_near_sharp_step {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X T Ch : Finset V) (ord : Finset V → V → List V)
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hord : SCGen.IsSlotOrder H ord) (hChX : Ch ⊆ X)
    (s : V → ℂ) (s0 : V → ℝ)
    {C_rpc η r_d δ δs γ : ℝ}
    (hCrpc : 0 ≤ C_rpc) (hη : 0 < η) (hr0 : 0 < r_d) (hr1 : r_d < 1)
    (hr_eq : (1 + η) * (d : ℝ) ^ (-(3 / 10 : ℝ)) = r_d)
    (hδ0 : 0 < δ) (hδs0 : 0 < δs)
    (hγdef : γ = 32 * δs + 516 * ((d : ℝ) + 1) * δ)
    (hγ1 : γ ≤ 1)
    (hδ_close : 4 * δs * Real.sqrt C_rpc / (1 - Real.sqrt r_d) ≤ δ)
    (hs0_bounds : ∀ v, 0 ≤ s0 v ∧ s0 v ≤ 2)
    (hs_diff : ∀ v, ‖s v - (s0 v : ℂ)‖ ≤ if v ∈ Ch then δs else 0)
    (hBsq_bound : ∀ R' u, (ord R' u).length ≤ d →
      ((SCGen.kids (R'.erase u) (ord R' u)).map
        (fun p => zf_near_edgeB ord s0 γ R' u p ^ 2)).sum ≤ (1 + η) / (d : ℝ))
    (hRPC : ∀ (v : V) (l : ℕ), ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v i ≤
      C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l)
    {n : ℕ}
    (hih_err : ∀ R' ⊆ T, R'.card ≤ n → ∀ u ∈ R', (ord R' u).length ≤ d →
      ‖zf_near_zCx ord s R' u - (zf_near_zReal ord s0 R' u : ℂ)‖ ≤ δ)
    {R : Finset V} (hRT : R ⊆ T) (hcard : R.card ≤ n + 1)
    {v : V} (hv : v ∈ R) (hlen : (ord R v).length ≤ d) :
    ‖zf_near_zCx ord s R v - (zf_near_zReal ord s0 R v : ℂ)‖ ≤ δ := by
  have hγ0 : 0 ≤ γ := by rw [hγdef]; positivity
  have hs_diff_le : ∀ u, ‖s u - (s0 u : ℂ)‖ ≤ δs := fun u =>
    (hs_diff u).trans (by split_ifs <;> linarith)
  have hstep_all : ∀ R' ⊆ R, ∀ u ∈ R', (ord R' u).length ≤ d →
      ‖zf_near_zCx ord s R' u - (zf_near_zReal ord s0 R' u : ℂ)‖ ≤
        (if u ∈ Ch then 4 * δs else 0) +
          ((SCGen.kids (R'.erase u) (ord R' u)).map (fun p =>
            zf_near_edgeB ord s0 γ R' u p *
              ‖zf_near_zCx ord s p.1 p.2 - (zf_near_zReal ord s0 p.1 p.2 : ℂ)‖)).sum := by
    intro R' hR'R u hu hulen
    set ks := SCGen.kids (R'.erase u) (ord R' u)
    have hklen : ks.length ≤ d + 1 := by rw [SCGen.length_kids]; omega
    have hchild_err : ∀ i : Fin ks.length,
        ‖zf_near_zCx ord s ks[i].1 ks[i].2 - (zf_near_zReal ord s0 ks[i].1 ks[i].2 : ℂ)‖ ≤ δ := by
      intro i
      have hp : ks[i] ∈ ks := List.getElem_mem _
      have hp_sub : ks[i].1 ⊆ R'.erase u := (SCGen.mem_kids hp).1
      have hpT : ks[i].1 ⊆ T := ((hp_sub.trans (erase_subset u R')).trans hR'R).trans hRT
      have hpc : ks[i].1.card ≤ n := by
        have h1 := card_le_card hp_sub
        have h2 := card_erase_lt_of_mem hu
        have h3 := card_le_card hR'R
        omega
      have hpm : ks[i].2 ∈ ks[i].1 := SCGen.kids_root_mem (fun z hz => by
          have := ((hord R' u).2 z).1 hz; exact mem_erase.2 ⟨this.2.1, this.1⟩)
        (hord R' u).1 hp
      exact hih_err ks[i].1 hpT hpc ks[i].2 hpm (zf_near_kids_deg_le hord hdeg hp)
    have hos := zf_near_one_step hklen (hs0_bounds u).1 (hs0_bounds u).2 hδs0.le hδ0.le
      hγdef hγ1 (hs_diff_le u)
      (z0 := fun i : Fin ks.length => zf_near_zReal ord s0 ks[i].1 ks[i].2)
      (z := fun i : Fin ks.length => zf_near_zCx ord s ks[i].1 ks[i].2) hchild_err
    rw [← zf_near_list_prod_fin (L := ks) (f := fun p => zf_near_csech (zf_near_zCx ord s p.1 p.2)),
      ← zf_near_list_prod_fin (L := ks) (f := fun p => (Real.cosh (zf_near_zReal ord s0 p.1 p.2))⁻¹),
      ← zf_near_zCx_eq ord s hu, ← zf_near_zReal_eq ord s0 hu] at hos
    have hsrc_le : 4 * ‖s u - (s0 u : ℂ)‖ ≤ if u ∈ Ch then 4 * δs else 0 := by
      have := hs_diff u
      split_ifs at this ⊢ <;> linarith
    have hsum_eq : ∑ i : Fin ks.length,
        zf_near_B (s0 u) (fun j : Fin ks.length => zf_near_zReal ord s0 ks[j].1 ks[j].2) γ i *
          ‖zf_near_zCx ord s ks[i].1 ks[i].2 - (zf_near_zReal ord s0 ks[i].1 ks[i].2 : ℂ)‖ =
        (ks.map (fun p => zf_near_edgeB ord s0 γ R' u p *
          ‖zf_near_zCx ord s p.1 p.2 - (zf_near_zReal ord s0 p.1 p.2 : ℂ)‖)).sum := by
      rw [zf_near_list_sum_fin]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      dsimp only [zf_near_B, zf_near_edgeB]
      rw [zf_near_list_prod_fin]
    exact hos.trans (by rw [hsum_eq]; exact add_le_add hsrc_le le_rfl)
  have hunroll := zf_near_err_le_sum_Wdepth hord hdeg s0 hγ0 (srcVal := 4 * δs)
    (by positivity) Ch (fun R' u => ‖zf_near_zCx ord s R' u - (zf_near_zReal ord s0 R' u : ℂ)‖)
    R hstep_all R.card R (subset_refl R) le_rfl v hv hlen
  have hW_bound : ∀ l : ℕ, zf_near_Wdepth ord s0 γ (4 * δs) Ch l R v ≤
      4 * δs * Real.sqrt C_rpc * (Real.sqrt r_d) ^ l := by
    intro l
    have hcs := zf_near_Wdepth_sq_le hord hdeg s0 hγ0 (srcVal := 4 * δs) (by positivity)
      (q := (1 + η) / (d : ℝ)) (by positivity) Ch hBsq_bound l R v hlen
    have hN := zf_near_inv_d_pow_mul_Npaths_le hord hChX hRT d l hv
    have hrpc := hRPC v l
    have hsq : zf_near_Wdepth ord s0 γ (4 * δs) Ch l R v ^ 2 ≤
        (4 * δs * Real.sqrt C_rpc * (Real.sqrt r_d) ^ l) ^ 2 := by
      have h1 : ((1 + η) / (d : ℝ)) ^ l * zf_near_Npaths ord Ch l R v =
          (1 + η) ^ l * (((d : ℝ)⁻¹) ^ l * zf_near_Npaths ord Ch l R v) := by
        rw [div_eq_mul_inv, mul_pow, mul_assoc]
      have h2 : (1 + η) ^ l * (((d : ℝ)⁻¹) ^ l * zf_near_Npaths ord Ch l R v) ≤
          C_rpc * r_d ^ l := by
        calc (1 + η) ^ l * (((d : ℝ)⁻¹) ^ l * zf_near_Npaths ord Ch l R v)
            ≤ (1 + η) ^ l * (C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l) :=
              mul_le_mul_of_nonneg_left (hN.trans hrpc) (by positivity)
          _ = C_rpc * ((1 + η) * (d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l := by rw [mul_pow]; ring
          _ = C_rpc * r_d ^ l := by rw [hr_eq]
      have h3 : (4 * δs * Real.sqrt C_rpc * (Real.sqrt r_d) ^ l) ^ 2 =
          (4 * δs) ^ 2 * (C_rpc * r_d ^ l) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hCrpc, ← pow_mul, mul_comm l 2, pow_mul,
          Real.sq_sqrt hr0.le]
        ring
      rw [h3]
      calc zf_near_Wdepth ord s0 γ (4 * δs) Ch l R v ^ 2
          ≤ (4 * δs) ^ 2 * ((1 + η) / (d : ℝ)) ^ l * zf_near_Npaths ord Ch l R v := hcs
        _ = (4 * δs) ^ 2 * (((1 + η) / (d : ℝ)) ^ l * zf_near_Npaths ord Ch l R v) := by ring
        _ = (4 * δs) ^ 2 * ((1 + η) ^ l * (((d : ℝ)⁻¹) ^ l * zf_near_Npaths ord Ch l R v)) := by
            rw [h1]
        _ ≤ (4 * δs) ^ 2 * (C_rpc * r_d ^ l) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hnn : 0 ≤ 4 * δs * Real.sqrt C_rpc * (Real.sqrt r_d) ^ l := by positivity
    have hWnn := zf_near_Wdepth_nonneg ord s0 hγ0 (srcVal := 4 * δs) (by positivity) Ch l R v
    nlinarith
  have hsqrt_r_lt : Real.sqrt r_d < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hgeom : ∑ l ∈ range R.card, (Real.sqrt r_d) ^ l ≤ 1 / (1 - Real.sqrt r_d) := by
    rw [geom_sum_eq hsqrt_r_lt.ne]
    have h1m : 0 < 1 - Real.sqrt r_d := by linarith
    have hneg : (Real.sqrt r_d ^ R.card - 1) / (Real.sqrt r_d - 1) =
        (1 - Real.sqrt r_d ^ R.card) / (1 - Real.sqrt r_d) := by
      field_simp [h1m.ne', (show Real.sqrt r_d - 1 ≠ 0 by linarith)]; ring
    rw [hneg]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.sqrt_nonneg r_d) R.card])
      h1m.le
  calc ‖zf_near_zCx ord s R v - (zf_near_zReal ord s0 R v : ℂ)‖
      ≤ ∑ l ∈ range R.card, zf_near_Wdepth ord s0 γ (4 * δs) Ch l R v := hunroll
    _ ≤ ∑ l ∈ range R.card, 4 * δs * Real.sqrt C_rpc * (Real.sqrt r_d) ^ l :=
        Finset.sum_le_sum fun l _ => hW_bound l
    _ = 4 * δs * Real.sqrt C_rpc * ∑ l ∈ range R.card, (Real.sqrt r_d) ^ l := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * δs * Real.sqrt C_rpc * (1 / (1 - Real.sqrt r_d)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 4 * δs * Real.sqrt C_rpc / (1 - Real.sqrt r_d) := by ring
    _ ≤ δ := hδ_close

private lemma zf_near_strong_ind {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X T Ch : Finset V) (ord : Finset V → V → List V)
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hord : SCGen.IsSlotOrder H ord) (hChX : Ch ⊆ X)
    (b : V → ℂ) (s : V → ℂ) (s0 : V → ℝ)
    {C_rpc η r_d δ δs γ : ℝ}
    (hCrpc : 0 ≤ C_rpc) (hη : 0 < η) (hr0 : 0 < r_d) (hr1 : r_d < 1)
    (hr_eq : (1 + η) * (d : ℝ) ^ (-(3 / 10 : ℝ)) = r_d)
    (hδ0 : 0 < δ) (hδs0 : 0 < δs)
    (hγdef : γ = 32 * δs + 516 * ((d : ℝ) + 1) * δ)
    (hγ1 : γ ≤ 1) (hγ_eta : 3 * (d : ℝ) * γ ≤ η / (d : ℝ))
    (hδ_close : 4 * δs * Real.sqrt C_rpc / (1 - Real.sqrt r_d) ≤ δ)
    (hs_sq : ∀ v, s v ^ 2 = b v)
    (hs0_bounds : ∀ v, 0 ≤ s0 v ∧ s0 v ≤ 2)
    (hs0_sq : ∀ v, s0 v ^ 2 ≤ lamc d)
    (hs_diff : ∀ v, ‖s v - (s0 v : ℂ)‖ ≤ if v ∈ Ch then δs else 0)
    (hRPC : ∀ (v : V) (l : ℕ), ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v i ≤
      C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l) :
    ∀ n : ℕ, ∀ R ⊆ T, R.card ≤ n →
      SCGen.Zf H b R ≠ 0 ∧
      (∀ v ∈ R, SCGen.vacf H b R v = zf_near_csech (zf_near_zCx ord s R v) ^ 2 ∧
        ‖zf_near_zCx ord s R v - (zf_near_zReal ord s0 R v : ℂ)‖ ≤
          4 * δs + 2 * ((d : ℝ) + 1) * δ) ∧
      (∀ v ∈ R, (ord R v).length ≤ d →
        ‖zf_near_zCx ord s R v - (zf_near_zReal ord s0 R v : ℂ)‖ ≤ δ) := by
  have hγ0 : 0 ≤ γ := by rw [hγdef]; positivity
  have hγ1' : 32 * δs + 516 * ((d : ℝ) + 1) * δ ≤ 1 := hγdef ▸ hγ1
  have hs_diff_le : ∀ v, ‖s v - (s0 v : ℂ)‖ ≤ δs := fun v =>
    (hs_diff v).trans (by split_ifs <;> linarith)
  have hBsq_bound : ∀ R' u, (ord R' u).length ≤ d →
      ((SCGen.kids (R'.erase u) (ord R' u)).map
        (fun p => zf_near_edgeB ord s0 γ R' u p ^ 2)).sum ≤ (1 + η) / (d : ℝ) := by
    intro R' u hlen
    set ks := SCGen.kids (R'.erase u) (ord R' u)
    have hks_len : ks.length ≤ d := by rw [SCGen.length_kids]; exact hlen
    rw [zf_near_list_sum_fin]
    have heq : ∀ j : Fin ks.length, zf_near_edgeB ord s0 γ R' u ks[j] =
        zf_near_B (s0 u) (fun i : Fin ks.length => zf_near_zReal ord s0 ks[i].1 ks[i].2) γ j := by
      intro j
      dsimp only [zf_near_edgeB, zf_near_B]
      rw [zf_near_list_prod_fin]
    simp_rw [heq]
    have hsum := zf_near_sum_B_sq_le hd hks_len (hs0_bounds u).1 (hs0_sq u) hγ0 hγ1
      (fun i : Fin ks.length => zf_near_zReal ord s0 ks[i].1 ks[i].2)
    have hrhs : (d : ℝ)⁻¹ + 3 * (d : ℝ) * γ ≤ (1 + η) / (d : ℝ) := by
      rw [add_div, one_div]; linarith
    exact hsum.trans hrhs
  intro n
  induction n with
  | zero =>
    intro R _ hcard
    have hRe : R = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    subst hRe
    exact ⟨by rw [zf_near_Zf_empty]; exact one_ne_zero,
      fun v hv => absurd hv (notMem_empty _),
      fun v hv => absurd hv (notMem_empty _)⟩
  | succ n ih =>
    intro R hRT hcard
    by_cases hle : R.card ≤ n
    · exact ih R hRT hle
    have hRne : R.Nonempty := card_pos.1 (by omega)
    have hchild_prop : ∀ v ∈ R, ∀ p ∈ SCGen.kids (R.erase v) (ord R v),
        p.1 ⊆ T ∧ p.1.card ≤ n ∧ p.2 ∈ p.1 ∧ (ord p.1 p.2).length ≤ d ∧
        SCGen.vacf H b p.1 p.2 = zf_near_csech (zf_near_zCx ord s p.1 p.2) ^ 2 ∧
        ‖zf_near_zCx ord s p.1 p.2 - (zf_near_zReal ord s0 p.1 p.2 : ℂ)‖ ≤ δ := by
      intro v hv p hp
      have hsub : p.1 ⊆ R.erase v := (SCGen.mem_kids hp).1
      have hpT : p.1 ⊆ T := (hsub.trans (erase_subset v R)).trans hRT
      have hpc : p.1.card ≤ n := by
        have := card_le_card hsub; rw [card_erase_of_mem hv] at this; omega
      have hpm : p.2 ∈ p.1 := SCGen.kids_root_mem (fun z hz => by
          have := ((hord R v).2 z).1 hz; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord R v).1 hp
      have hpd : (ord p.1 p.2).length ≤ d := zf_near_kids_deg_le hord hdeg hp
      have hihp := ih p.1 hpT hpc
      exact ⟨hpT, hpc, hpm, hpd, (hihp.2.1 p.2 hpm).1, hihp.2.2 p.2 hpm hpd⟩
    have hZf_step : ∀ v ∈ R,
        let ks := SCGen.kids (R.erase v) (ord R v)
        let w := s v * (ks.map (fun p => zf_near_csech (zf_near_zCx ord s p.1 p.2))).prod
        w ∈ zf_near_Kw ∧
        SCGen.Zf H b R = SCGen.Zf H b (R.erase v) * (1 + w ^ 2) ∧
        SCGen.Zf H b (R.erase v) ≠ 0 := by
      intro v hv
      set ks := SCGen.kids (R.erase v) (ord R v)
      have hZerase : ∀ R' ⊆ R.erase v, SCGen.Zf H b R' ≠ 0 := fun R' hR' =>
        (ih R' ((hR'.trans (erase_subset v R)).trans hRT)
          (by have := card_le_card hR'; rw [card_erase_of_mem hv] at this; omega)).1
      have hZf := zf_near_Zf_eq_mul_one_add b hord hv hZerase
      have hprod_eq : (ks.map (fun p => SCGen.vacf H b p.1 p.2)).prod =
          (ks.map (fun p => zf_near_csech (zf_near_zCx ord s p.1 p.2))).prod ^ 2 := by
        rw [← zf_near_list_prod_sq]
        congr 1
        exact List.map_congr_left fun p hp => (hchild_prop v hv p hp).2.2.2.2.1
      rw [hprod_eq, ← hs_sq v, ← mul_pow] at hZf
      have hklen : ks.length ≤ d + 1 := by
        rw [SCGen.length_kids]; exact zf_near_ord_len_le hord hdeg R v
      have hwKw : s v * (ks.map (fun p => zf_near_csech (zf_near_zCx ord s p.1 p.2))).prod ∈
          zf_near_Kw := by
        rw [zf_near_list_prod_fin]
        exact (zf_near_w_pert hklen (hs0_bounds v).1 (hs0_bounds v).2 hδs0.le hδ0.le hγ1'
          (hs_diff_le v) (z0 := fun i : Fin ks.length => zf_near_zReal ord s0 ks[i].1 ks[i].2)
          (fun i => (hchild_prop v hv ks[i] (List.getElem_mem _)).2.2.2.2.2)).2.2
      exact ⟨hwKw, hZf, hZerase (R.erase v) (subset_refl _)⟩
    obtain ⟨v0, hv0⟩ := hRne
    have hZf_ne : SCGen.Zf H b R ≠ 0 := by
      obtain ⟨hwKw, hZf, hZe⟩ := hZf_step v0 hv0
      rw [hZf]
      refine mul_ne_zero hZe ?_
      rw [add_comm]
      exact Complex.slitPlane_ne_zero (zf_near_sq_add_one_mem_slit hwKw)
    have hpart2 : ∀ v ∈ R, SCGen.vacf H b R v = zf_near_csech (zf_near_zCx ord s R v) ^ 2 ∧
        ‖zf_near_zCx ord s R v - (zf_near_zReal ord s0 R v : ℂ)‖ ≤
          4 * δs + 2 * ((d : ℝ) + 1) * δ := by
      intro v hv
      obtain ⟨hwKw, hZf, hZe⟩ := hZf_step v hv
      set ks := SCGen.kids (R.erase v) (ord R v)
      have hvac : SCGen.vacf H b R v = zf_near_csech (zf_near_zCx ord s R v) ^ 2 := by
        unfold SCGen.vacf
        rw [hZf, div_mul_eq_div_div, div_self hZe, one_div,
          zf_near_inv_one_add_sq_eq_csech_sq hwKw, zf_near_zCx_eq ord s hv]
      have hklen : ks.length ≤ d + 1 := by
        rw [SCGen.length_kids]; exact zf_near_ord_len_le hord hdeg R v
      have hstep := zf_near_one_step hklen (hs0_bounds v).1 (hs0_bounds v).2 hδs0.le hδ0.le
        hγdef hγ1 (hs_diff_le v)
        (z0 := fun i : Fin ks.length => zf_near_zReal ord s0 ks[i].1 ks[i].2)
        (z := fun i : Fin ks.length => zf_near_zCx ord s ks[i].1 ks[i].2)
        (fun i => (hchild_prop v hv ks[i] (List.getElem_mem _)).2.2.2.2.2)
      rw [← zf_near_list_prod_fin (L := ks) (f := fun p => zf_near_csech (zf_near_zCx ord s p.1 p.2)),
        ← zf_near_list_prod_fin (L := ks) (f := fun p => (Real.cosh (zf_near_zReal ord s0 p.1 p.2))⁻¹),
        ← zf_near_zCx_eq ord s hv, ← zf_near_zReal_eq ord s0 hv] at hstep
      have hsum_le : ∑ i : Fin ks.length,
          zf_near_B (s0 v) (fun j : Fin ks.length => zf_near_zReal ord s0 ks[j].1 ks[j].2) γ i *
            ‖zf_near_zCx ord s ks[i].1 ks[i].2 - (zf_near_zReal ord s0 ks[i].1 ks[i].2 : ℂ)‖ ≤
          2 * ((d : ℝ) + 1) * δ := by
        calc ∑ i : Fin ks.length,
              zf_near_B (s0 v) (fun j : Fin ks.length => zf_near_zReal ord s0 ks[j].1 ks[j].2) γ i *
                ‖zf_near_zCx ord s ks[i].1 ks[i].2 - (zf_near_zReal ord s0 ks[i].1 ks[i].2 : ℂ)‖
            ≤ ∑ i : Fin ks.length, 2 * δ := Finset.sum_le_sum fun i _ =>
              mul_le_mul (zf_near_B_le_two _ _ hγ1 i)
                (hchild_prop v hv ks[i] (List.getElem_mem _)).2.2.2.2.2
                (norm_nonneg _) (by norm_num)
          _ = (ks.length : ℝ) * (2 * δ) := by simp
          _ ≤ ((d : ℝ) + 1) * (2 * δ) := by
              have : (ks.length : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hklen
              nlinarith
          _ = 2 * ((d : ℝ) + 1) * δ := by ring
      refine ⟨hvac, hstep.trans (add_le_add (by linarith [hs_diff_le v]) hsum_le)⟩
    have hpart3 : ∀ v ∈ R, (ord R v).length ≤ d →
        ‖zf_near_zCx ord s R v - (zf_near_zReal ord s0 R v : ℂ)‖ ≤ δ :=
      fun v hv hlen => zf_near_sharp_step hd H X T Ch ord hdeg hord hChX s s0
        hCrpc hη hr0 hr1 hr_eq hδ0 hδs0 hγdef hγ1 hδ_close hs0_bounds hs_diff hBsq_bound hRPC
        (fun R' hR' hc => (ih R' hR' hc).2.2) hRT hcard hv hlen
    exact ⟨hZf_ne, hpart2, hpart3⟩

private lemma zf_near_fixed_x {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) (hdeg : ∀ v, H.degree v ≤ d + 1)
    (T : Finset V) (b₀ : V → ℝ) (hb₀ : ∀ v, 0 ≤ b₀ v ∧ b₀ v ≤ lamc d)
    (Ch : Finset V) (hChX : Ch ⊆ X)
    {C_rpc η r_d δ δs τ ε : ℝ}
    (hCrpc : 0 ≤ C_rpc) (hη : 0 < η) (hr0 : 0 < r_d) (hr1 : r_d < 1)
    (hr_eq : (1 + η) * (d : ℝ) ^ (-(3 / 10 : ℝ)) = r_d)
    (hδ0 : 0 < δ) (hδs0 : 0 < δs) (_hτ0 : 0 < τ) (hτhalf : τ ≤ 1 / 2)
    (h4τ : 4 * Real.sqrt τ ≤ δs)
    (hγ1 : 32 * δs + 516 * ((d : ℝ) + 1) * δ ≤ 1)
    (hγ_eta : 3 * (d : ℝ) * (32 * δs + 516 * ((d : ℝ) + 1) * δ) ≤ η / (d : ℝ))
    (hγ_eps : 4 * (32 * δs + 516 * ((d : ℝ) + 1) * δ) ≤ ε)
    (hδ_close : 4 * δs * Real.sqrt C_rpc / (1 - Real.sqrt r_d) ≤ δ)
    (hRPC : ∀ (v : V) (l : ℕ), ∑ i ∈ X, Walks.greenLen (SCClkRows.restr H T) d l v i ≤
      C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l)
    (y : V → ℂ) (x : V → ℝ)
    (hx : ∀ i ∈ Ch, 0 ≤ x i ∧ x i ≤ 1 ∧ ‖y i - (x i : ℂ)‖ ≤ τ) :
    (∀ R ⊆ T, SCGen.Zf H (actC d b₀ Ch y) R ≠ 0) ∧
    (∀ R ⊆ T, ∀ v ∈ R,
      ‖SCGen.vacf H (actC d b₀ Ch y) R v - SCGen.vacf H (actC d b₀ Ch (cl x)) R v‖ ≤ ε) := by
  let ord : Finset V → V → List V := fun R v => ((R.erase v).filter (H.Adj v)).toList
  have hord : SCGen.IsSlotOrder H ord := SCGen.isSlotOrder_canon
  let b : V → ℂ := actC d b₀ Ch y
  let breal : V → ℝ := fun v => if v ∈ Ch then SCArms.rootAct d (x v) else b₀ v
  let s : V → ℂ := fun v => zf_near_csqrt (b v)
  let s0 : V → ℝ := fun v => Real.sqrt (breal v)
  set γ : ℝ := 32 * δs + 516 * ((d : ℝ) + 1) * δ with hγdef
  have hbreal : ∀ v, 0 ≤ breal v ∧ breal v ≤ lamc d := fun v => by
    dsimp only [breal]
    split_ifs with hv
    · exact zf_near_rootAct_bounds hd (hx v hv).1 (hx v hv).2.1
    · exact hb₀ v
  have hbx : actC d b₀ Ch (cl x) = fun v => (breal v : ℂ) := by
    funext v
    unfold actC cl
    dsimp only [breal]
    split_ifs with hv
    · exact zf_near_rootActC_ofReal d (x v)
    · rfl
  have hs_sq : ∀ v, s v ^ 2 = b v := fun v => zf_near_csqrt_sq (b v)
  have hs0_bounds : ∀ v, 0 ≤ s0 v ∧ s0 v ≤ 2 := fun v =>
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [(hbreal v).2, zf_near_lamc_le_four hd]⟩⟩
  have hs0_sq : ∀ v, s0 v ^ 2 ≤ lamc d := fun v => by
    rw [Real.sq_sqrt (hbreal v).1]; exact (hbreal v).2
  have hs_diff_not : ∀ v, v ∉ Ch → s v = (s0 v : ℂ) := fun v hv => by
    dsimp only [s, s0, b, breal]
    unfold actC
    rw [if_neg hv, if_neg hv]
    exact zf_near_csqrt_ofReal (hb₀ v).1
  have hs_diff : ∀ v, ‖s v - (s0 v : ℂ)‖ ≤ if v ∈ Ch then δs else 0 := fun v => by
    split_ifs with hv
    · have hact := zf_near_rootActC_sub_le hd hτhalf (hx v hv).1 (hx v hv).2.1 (hx v hv).2.2
      have hrt : 0 ≤ SCArms.rootAct d (x v) := (zf_near_rootAct_bounds hd (hx v hv).1 (hx v hv).2.1).1
      have hsq := zf_near_norm_csqrt_sub_le (rootActC d (y v)) hrt
      have h1 : ‖s v - (s0 v : ℂ)‖ ≤ Real.sqrt (16 * τ) := by
        dsimp only [s, s0, b, breal]
        unfold actC
        rw [if_pos hv, if_pos hv]
        exact hsq.trans (Real.sqrt_le_sqrt hact)
      have h16 : Real.sqrt (16 * τ) = 4 * Real.sqrt τ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
          show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    · rw [hs_diff_not v hv, sub_self, norm_zero]
  have hind := zf_near_strong_ind hd H X T Ch ord hdeg hord hChX b s s0
    hCrpc hη hr0 hr1 hr_eq hδ0 hδs0 hγdef hγ1 hγ_eta hδ_close hs_sq hs0_bounds hs0_sq hs_diff hRPC
  refine ⟨fun R hRT => (hind R.card R hRT le_rfl).1, fun R hRT v hv => ?_⟩
  obtain ⟨hvac_cx, hangle⟩ := (hind R.card R hRT le_rfl).2.1 v hv
  rw [hbx, zf_near_vacf_ofReal, zf_near_vacf_real_eq_cosh_inv_sq hord (fun u => (hbreal u).1)
    R.card R le_rfl v hv, hvac_cx]
  have hreal_sq : ((((Real.cosh (zf_near_zReal ord s0 R v))⁻¹) ^ 2 : ℝ) : ℂ) =
      zf_near_csech (zf_near_zReal ord s0 R v : ℂ) ^ 2 := by
    rw [Complex.ofReal_pow, ← zf_near_csech_ofReal]
  rw [hreal_sq]
  have hcoarse : 4 * δs + 2 * ((d : ℝ) + 1) * δ ≤ 1 / 2 := by nlinarith
  have hst_cx : zf_near_zCx ord s R v ∈ zf_near_stripHalf := by
    show |(zf_near_zCx ord s R v).im| ≤ 1 / 2
    have h1 := Complex.abs_im_le_norm (zf_near_zCx ord s R v - (zf_near_zReal ord s0 R v : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    linarith
  have hst_re : (zf_near_zReal ord s0 R v : ℂ) ∈ zf_near_stripHalf := by
    show |((zf_near_zReal ord s0 R v : ℂ)).im| ≤ 1 / 2; simp
  have hvdiff := zf_near_norm_csech_sq_sub_le hst_cx hst_re
  have h32 : 32 * (4 * δs + 2 * ((d : ℝ) + 1) * δ) ≤ 4 * γ := by
    rw [hγdef]; nlinarith
  linarith

/-- **[ZF]** (sparse.md:88–96): frozen statement `ZFStmt d` (`SCSparseDefs.lean:458`) from
`H_root_paths : RPCStmt d` (`SCSparseDefs.lean:444`). -/
theorem zf_near_proof {d : ℕ} (hd : 2 ≤ d) (H_root_paths : RPCStmt d) : ZFStmt d := by
  intro ε hε
  obtain ⟨L₀, C_rpc, hCrpc, hRPC⟩ := H_root_paths
  refine ⟨L₀, fun L hL => ?_⟩
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  set qd0 : ℝ := (d : ℝ) ^ (-(3 / 10 : ℝ)) with hqd0
  have hqd0_pos : 0 < qd0 := Real.rpow_pos_of_pos hdpos _
  have hqd0_lt : qd0 < 1 := Real.rpow_lt_one_of_one_lt_of_neg hd1 (by norm_num)
  set r_d : ℝ := (1 + qd0) / 2 with hrd
  have hr0 : 0 < r_d := by linarith
  have hr1 : r_d < 1 := by linarith
  set η : ℝ := (d : ℝ) ^ ((3 / 10 : ℝ)) * r_d - 1 with hηdef
  have hinv_rpow : (d : ℝ) ^ ((3 / 10 : ℝ)) * qd0 = 1 := by
    rw [hqd0, ← Real.rpow_add hdpos]; norm_num
  have hη : 0 < η := by
    have hmul : (d : ℝ) ^ ((3 / 10 : ℝ)) * qd0 < (d : ℝ) ^ ((3 / 10 : ℝ)) * r_d :=
      mul_lt_mul_of_pos_left (by linarith) (Real.rpow_pos_of_pos hdpos _)
    linarith
  have hr_eq : (1 + η) * qd0 = r_d := by
    have : 1 + η = (d : ℝ) ^ ((3 / 10 : ℝ)) * r_d := by linarith
    rw [this, mul_right_comm, hinv_rpow, one_mul]
  set γ_max : ℝ := min 1 (min (η / (3 * (d : ℝ) ^ 2)) (ε / 4)) with hγmax
  have hγmax_pos : 0 < γ_max := by positivity
  set δ : ℝ := γ_max / (1032 * ((d : ℝ) + 1)) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hsqrt_r_lt : Real.sqrt r_d < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have h1m : 0 < 1 - Real.sqrt r_d := by linarith
  set δs : ℝ := min (γ_max / 64) (δ * (1 - Real.sqrt r_d) / (4 * (Real.sqrt C_rpc + 1))) with hδsdef
  have hδs0 : 0 < δs := by positivity
  set τ : ℝ := min (1 / 2) ((δs / 4) ^ 2) with hτdef
  have hτ0 : 0 < τ := by positivity
  have hτhalf : τ ≤ 1 / 2 := min_le_left _ _
  have h4τ : 4 * Real.sqrt τ ≤ δs := by
    have h1 : τ ≤ (δs / 4) ^ 2 := min_le_right _ _
    have h2 : Real.sqrt τ ≤ δs / 4 := (Real.sqrt_le_sqrt h1).trans
      (by rw [Real.sqrt_sq (by positivity)])
    linarith
  have hγ_le_max : 32 * δs + 516 * ((d : ℝ) + 1) * δ ≤ γ_max := by
    have h1 : 32 * δs ≤ γ_max / 2 := by
      have : δs ≤ γ_max / 64 := min_le_left _ _; linarith
    have h2 : 516 * ((d : ℝ) + 1) * δ = γ_max / 2 := by
      rw [hδdef]; field_simp [(show (d : ℝ) + 1 ≠ 0 by positivity)]; ring
    linarith
  have hγ1 : 32 * δs + 516 * ((d : ℝ) + 1) * δ ≤ 1 :=
    hγ_le_max.trans (min_le_left _ _)
  have hγ_eta : 3 * (d : ℝ) * (32 * δs + 516 * ((d : ℝ) + 1) * δ) ≤ η / (d : ℝ) := by
    have h1 : γ_max ≤ η / (3 * (d : ℝ) ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    calc 3 * (d : ℝ) * (32 * δs + 516 * ((d : ℝ) + 1) * δ)
        ≤ 3 * (d : ℝ) * (η / (3 * (d : ℝ) ^ 2)) := by
          gcongr; exact hγ_le_max.trans h1
      _ = η / (d : ℝ) := by field_simp [hdpos.ne']
  have hγ_eps : 4 * (32 * δs + 516 * ((d : ℝ) + 1) * δ) ≤ ε := by
    have h1 : γ_max ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hδ_close : 4 * δs * Real.sqrt C_rpc / (1 - Real.sqrt r_d) ≤ δ := by
    have h1 : δs ≤ δ * (1 - Real.sqrt r_d) / (4 * (Real.sqrt C_rpc + 1)) := min_le_right _ _
    have hden : 0 < Real.sqrt C_rpc + 1 := by positivity
    calc 4 * δs * Real.sqrt C_rpc / (1 - Real.sqrt r_d)
        ≤ 4 * (δ * (1 - Real.sqrt r_d) / (4 * (Real.sqrt C_rpc + 1))) *
            Real.sqrt C_rpc / (1 - Real.sqrt r_d) := by gcongr
      _ = δ * (Real.sqrt C_rpc / (Real.sqrt C_rpc + 1)) := by
          field_simp [h1m.ne', hden.ne']
      _ ≤ δ * 1 := by
          gcongr
          rw [div_le_one hden]; linarith
      _ = δ := mul_one _
  refine ⟨τ, hτ0, fun V _ _ H _ X par hdeg hpar T hT b₀ hb₀ Ch hChX y hy => ?_⟩
  have hRPC' := hRPC L hL V H X par hdeg hpar T hT
  constructor
  · let x0 : V → ℝ := fun i => if hi : i ∈ Ch then (hy i hi).choose else 0
    have hx0 : ∀ i ∈ Ch, 0 ≤ x0 i ∧ x0 i ≤ 1 ∧ ‖y i - (x0 i : ℂ)‖ ≤ τ := fun i hi => by
      dsimp only [x0]; rw [dif_pos hi]; exact (hy i hi).choose_spec
    exact (zf_near_fixed_x hd H X hdeg T b₀ hb₀ Ch hChX hCrpc hη hr0 hr1 hr_eq hδ0 hδs0 hτ0
      hτhalf h4τ hγ1 hγ_eta hγ_eps hδ_close hRPC' y x0 hx0).1
  · intro x hx
    exact (zf_near_fixed_x hd H X hdeg T b₀ hb₀ Ch hChX hCrpc hη hr0 hr1 hr_eq hδ0 hδs0 hτ0
      hτhalf h4τ hγ1 hγ_eta hγ_eps hδ_close hRPC' y x hx).2

end main

namespace N

/-- **[ZF]** (sparse.md:88–96): plan-signature alias (`PlanSigs.lean:38`). -/
theorem zf_near {d : ℕ} (hd : 2 ≤ d) (H_root_paths : RPCStmt d) : ZFStmt d :=
  zf_near_proof hd H_root_paths

end N

end SCSparse
end CritFPTAS

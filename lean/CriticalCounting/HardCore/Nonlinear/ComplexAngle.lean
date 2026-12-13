import CriticalCounting.HardCore.Params
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Holomorphic extension of the angular update `F`

Paper, §2 ("From Gram matching to a nonlinear identity"): "Take fixed rectangular complex
contours around `[0, 2]` inside a domain of analyticity of `F`."  Here
`F(y) = arsinh(√λ ∏_{i=1}^d sech y_i)` (`CriticalCounting.angF`).

This file makes "a domain of analyticity of `F`" explicit.

* `csech ζ = 1 / cosh ζ`, `casinh w = log (w + exp (log (w² + 1) / 2))` (principal branches), and
  `angFc lam z = casinh (√lam ∏ csech z_i)` — the complex extension of `angF`.
* `angFc_ofReal`: on real points `angFc` agrees with `angF`.
* The domain is the product of horizontal strips `stripPi k η = {z | ∀ i, |Im z_i| < η}`.
  For `0 < η ≤ 1/2` and `4 η k ≤ 1` the argument `w = √λ ∏ csech z_i` of `casinh` has
  `Re w > 0` and `‖w‖ ≤ 4` (`re_pos_and_norm_le`): writing `z_i = x_i + i y_i`, each factor
  `csech z_i · cosh x_i` is within `2|y_i|` of `1`, so the product is within
  `(1 + 2η)^k − 1 ≤ e^{1/2} − 1 < 1` of `1`.
* `casinh` is holomorphic on `{Re w > 0}` (there `w² + 1` and `w + √(w² + 1)` stay in the slit
  plane) and `‖casinh w‖ ≤ 8 + π` when moreover `‖w‖ ≤ 4`.

## Main results (critical activity `λ = λ_c(d)`, `d ≥ 2`, strip half-width `η_d = 1/(4d)`)

* `differentiableOn_angFc`: `angFc (lamC d)` is complex differentiable on
  `stripPi d (etaD d)`, an open product neighbourhood of `[0, 2]^d` (indeed of `ℝ^d`).
* `norm_angFc_le`: `‖angFc (lamC d) z‖ ≤ 8 + π` on `stripPi d (etaD d)`.
* `angFc_ofReal`: `angFc lam (y : ℂ^k) = angF lam y` for real `y`.

## Deviations

* The paper only needs *some* domain of analyticity around `[0, 2]^d`; we use the product of
  horizontal strips of half-width `1/(4d)` (no restriction on real parts) and the explicit
  bound `8 + π`.  Analyticity is stated as complex (Fréchet) differentiability on an open set.
-/

noncomputable section

namespace CriticalCounting.Nonlinear

open Complex Finset

/-- Complex `sech = 1 / cosh`. -/
def csech (ζ : ℂ) : ℂ := (Complex.cosh ζ)⁻¹

/-- The principal square root of `w² + 1`, written as `exp (log (w² + 1) / 2)`. -/
def csqrt1 (w : ℂ) : ℂ := Complex.exp (Complex.log (w ^ 2 + 1) / 2)

/-- Complex `arsinh w = log (w + √(w² + 1))` with principal branches. -/
def casinh (w : ℂ) : ℂ := Complex.log (w + csqrt1 w)

/-- The complex extension of the angular update: `angFc lam z = arsinh (√lam ∏ sech z_i)`. -/
def angFc (lam : ℝ) {k : ℕ} (z : Fin k → ℂ) : ℂ :=
  casinh ((Real.sqrt lam : ℂ) * ∏ i, csech (z i))

/-- The horizontal strip `{ζ : |Im ζ| < η}`. -/
def strip (η : ℝ) : Set ℂ := {ζ | |ζ.im| < η}

/-- The product of strips `{z : ∀ i, |Im z_i| < η}`. -/
def stripPi (k : ℕ) (η : ℝ) : Set (Fin k → ℂ) := Set.univ.pi fun _ => strip η

/-- The strip half-width used for `d` slots: `η_d = 1/(4d)`. -/
def etaD (d : ℕ) : ℝ := 1 / (4 * d)

/-! ### Real points -/

lemma csech_ofReal (x : ℝ) : csech (x : ℂ) = (((Real.cosh x)⁻¹ : ℝ) : ℂ) := by
  simp [csech, ← Complex.ofReal_cosh]

lemma casinh_ofReal (r : ℝ) : casinh (r : ℂ) = (Real.arsinh r : ℂ) := by
  have hu : (0 : ℝ) < r ^ 2 + 1 := by positivity
  have e : √(1 + r ^ 2) = Real.exp (Real.log (r ^ 2 + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), add_comm]
    ring_nf
  have h1 : csqrt1 (r : ℂ) = ((√(1 + r ^ 2) : ℝ) : ℂ) := by
    unfold csqrt1
    have : (r : ℂ) ^ 2 + 1 = ((r ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_log hu.le, e, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hpos : 0 ≤ r + √(1 + r ^ 2) := by
    rw [← Real.exp_arsinh]; exact (Real.exp_pos _).le
  unfold casinh
  rw [h1, ← Complex.ofReal_add, ← Complex.ofReal_log hpos]
  rfl

/-- **Agreement on real points**: `angFc lam (y : ℂ^k) = angF lam y`. -/
theorem angFc_ofReal (lam : ℝ) {k : ℕ} (y : Fin k → ℝ) :
    angFc lam (fun i => (y i : ℂ)) = (angF lam y : ℂ) := by
  unfold angFc angF
  simp_rw [csech_ofReal]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, casinh_ofReal]


/-! ### `cosh` on a horizontal line -/

lemma cosh_add_mul_I_eq (x y : ℝ) : Complex.cosh (x + y * I)
    = ((Real.cosh x * Real.cos y : ℝ) : ℂ) + ((Real.sinh x * Real.sin y : ℝ) : ℂ) * I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

lemma abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  have h1 := Real.cosh_sub_sinh x
  have h2 := Real.cosh_add_sinh x
  have e1 := Real.exp_pos (-x)
  have e2 := Real.exp_pos x
  rw [abs_le]; constructor <;> linarith

lemma norm_cosh_ge (x y : ℝ) : Real.cosh x * Real.cos y ≤ ‖Complex.cosh (x + y * I)‖ := by
  rw [cosh_add_mul_I_eq]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  refine le_trans ?_ (le_abs_self _)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  simp

lemma norm_cosh_sub_le (x y : ℝ) :
    ‖Complex.cosh (x + y * I) - (Real.cosh x : ℂ)‖ ≤ Real.cosh x * (y ^ 2 / 2 + |y|) := by
  rw [cosh_add_mul_I_eq]
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  simp only [mul_zero, sub_zero, mul_one, add_zero, zero_add, sub_self]
  have hc := Real.cosh_pos x
  have hcos1 := Real.cos_le_one y
  have hcos2 := Real.one_sub_sq_div_two_le_cos (x := y)
  have hsin := Real.abs_sin_le_abs (x := y)
  have hsh := abs_sinh_le_cosh x
  have e1 : |Real.cosh x * Real.cos y - Real.cosh x| ≤ Real.cosh x * (y ^ 2 / 2) := by
    rw [show Real.cosh x * Real.cos y - Real.cosh x = -(Real.cosh x * (1 - Real.cos y)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hc.le (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  have e2 : |Real.sinh x * Real.sin y| ≤ Real.cosh x * |y| := by
    rw [abs_mul]
    exact mul_le_mul hsh hsin (abs_nonneg _) hc.le
  nlinarith

/-- Each normalised factor `csech ζ · cosh (Re ζ)` is within `2 |Im ζ|` of `1`. -/
lemma norm_csech_mul_cosh_sub_one_le (ζ : ℂ) (h : |ζ.im| ≤ 1 / 2) :
    ‖csech ζ * (Real.cosh ζ.re : ℂ) - 1‖ ≤ 2 * |ζ.im| := by
  set x := ζ.re
  set y := ζ.im
  have hζ : ζ = (x : ℂ) + (y : ℂ) * I := (Complex.re_add_im ζ).symm
  have hc := Real.cosh_pos x
  have hcos : 0 < Real.cos y := by
    apply Real.cos_pos_of_mem_Ioo
    rw [abs_le] at h
    constructor <;> linarith [Real.two_le_pi]
  have hlow := norm_cosh_ge x y
  have hpos : 0 < ‖Complex.cosh ζ‖ := by
    rw [hζ]; exact lt_of_lt_of_le (mul_pos hc hcos) hlow
  have hne : Complex.cosh ζ ≠ 0 := norm_pos_iff.mp hpos
  have key : csech ζ * (Real.cosh x : ℂ) - 1 = ((Real.cosh x : ℂ) - Complex.cosh ζ) / Complex.cosh ζ := by
    unfold csech; field_simp
  rw [key, norm_div, div_le_iff₀ hpos, norm_sub_rev]
  have hup := norm_cosh_sub_le x y
  rw [← hζ] at hup hlow
  have hcos2 := Real.one_sub_sq_div_two_le_cos (x := y)
  have hy0 := abs_nonneg y
  have hyy : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  -- (y²/2 + |y|) ≤ 2|y| cos y
  have hnum : y ^ 2 / 2 + |y| ≤ 2 * |y| * Real.cos y := by
    have : y ^ 2 / 2 + |y| ≤ 2 * |y| * (1 - y ^ 2 / 2) := by
      rw [hyy]; nlinarith
    nlinarith
  calc ‖Complex.cosh ζ - (Real.cosh x : ℂ)‖ ≤ Real.cosh x * (y ^ 2 / 2 + |y|) := hup
    _ ≤ Real.cosh x * (2 * |y| * Real.cos y) := mul_le_mul_of_nonneg_left hnum hc.le
    _ = 2 * |y| * (Real.cosh x * Real.cos y) := by ring
    _ ≤ 2 * |y| * ‖Complex.cosh ζ‖ := mul_le_mul_of_nonneg_left hlow (by positivity)

lemma cosh_ne_zero_of_abs_im_le (ζ : ℂ) (h : |ζ.im| ≤ 1 / 2) : Complex.cosh ζ ≠ 0 := by
  have hcos : 0 < Real.cos ζ.im := by
    apply Real.cos_pos_of_mem_Ioo
    rw [abs_le] at h
    constructor <;> linarith [Real.two_le_pi]
  have hlow := norm_cosh_ge ζ.re ζ.im
  rw [Complex.re_add_im] at hlow
  exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (Real.cosh_pos _) hcos) hlow)

/-! ### Products of factors close to one -/

lemma norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (v : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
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
      have : ‖P‖ ≤ ‖P - 1‖ + ‖(1 : ℂ)‖ := by
        simpa using norm_le_norm_sub_add P 1
      simp at this; linarith
    have e : v a * P - 1 = (v a - 1) * P + (P - 1) := by ring
    rw [e]
    calc ‖(v a - 1) * P + (P - 1)‖ ≤ ‖v a - 1‖ * ‖P‖ + ‖P - 1‖ := by
          refine le_trans (norm_add_le _ _) ?_
          rw [norm_mul]
      _ ≤ ε * (1 + ε) ^ s.card + ((1 + ε) ^ s.card - 1) := by
          gcongr
      _ = (1 + ε) ^ (s.card + 1) - 1 := by ring

lemma exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (1 / 2)
  nlinarith

lemma one_add_pow_le_exp_half {η : ℝ} (hη : 0 ≤ η) {k : ℕ} (hk : 4 * η * k ≤ 1) :
    (1 + 2 * η) ^ k ≤ Real.exp (1 / 2) := by
  calc (1 + 2 * η) ^ k ≤ (Real.exp (2 * η)) ^ k := by
        gcongr
        linarith [Real.add_one_le_exp (2 * η)]
    _ = Real.exp (k * (2 * η)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by nlinarith)

/-! ### The argument of `casinh` on the strip product -/

lemma mem_strip_abs_le {η : ℝ} {ζ : ℂ} (h : ζ ∈ strip η) : |ζ.im| ≤ η := le_of_lt h

/-- On `stripPi k η` (`0 < η ≤ 1/2`, `4ηk ≤ 1`) the product `∏ csech z_i` is a positive real
times a complex number within `e^{1/2} − 1 < 1` of `1`. -/
lemma prod_csech_decomp {k : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hk : 4 * η * k ≤ 1)
    {z : Fin k → ℂ} (hz : z ∈ stripPi k η) :
    ∃ S : ℝ, 0 < S ∧ S ≤ 1 ∧ ∃ P : ℂ, ‖P - 1‖ ≤ Real.exp (1 / 2) - 1 ∧
      ∏ i, csech (z i) = (S : ℂ) * P := by
  have hzi : ∀ i, |(z i).im| ≤ η := fun i => mem_strip_abs_le (hz i (Set.mem_univ i))
  refine ⟨∏ i, (Real.cosh (z i).re)⁻¹, prod_sech_pos _, prod_sech_le_one _,
    ∏ i, (csech (z i) * (Real.cosh (z i).re : ℂ)), ?_, ?_⟩
  · have h1 := norm_prod_sub_one_le Finset.univ (fun i => csech (z i) * (Real.cosh (z i).re : ℂ))
      (ε := 2 * η) (by linarith) (fun i _ => le_trans
        (norm_csech_mul_cosh_sub_one_le (z i) ((hzi i).trans hη))
        (by linarith [hzi i]))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    linarith [one_add_pow_le_exp_half hη0 hk]
  · rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : (Real.cosh (z i).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    rw [Complex.ofReal_inv]
    field_simp

/-- On `stripPi k η` (`0 < η ≤ 1/2`, `4ηk ≤ 1`, `0 < λ`, `√λ ≤ 2`) the argument
`w = √λ ∏ csech z_i` satisfies `Re w > 0` and `‖w‖ ≤ 4`. -/
lemma re_pos_and_norm_le {k : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hk : 4 * η * k ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (hlam2 : √lam ≤ 2) {z : Fin k → ℂ} (hz : z ∈ stripPi k η) :
    0 < ((Real.sqrt lam : ℂ) * ∏ i, csech (z i)).re ∧
      ‖(Real.sqrt lam : ℂ) * ∏ i, csech (z i)‖ ≤ 4 := by
  obtain ⟨S, hS0, hS1, P, hP, hprod⟩ := prod_csech_decomp hη0 hη hk hz
  have he := exp_half_lt_two
  have hs : 0 < √lam := Real.sqrt_pos.mpr hlam
  rw [hprod, ← mul_assoc, ← Complex.ofReal_mul]
  constructor
  · rw [Complex.re_ofReal_mul]
    apply mul_pos (mul_pos hs hS0)
    have h1 : |(P - 1).re| ≤ ‖P - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re, abs_le] at h1
    linarith
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hs hS0)]
    have hPn : ‖P‖ ≤ 2 := by
      have : ‖P‖ ≤ ‖P - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_le_norm_sub_add P 1
      simp at this; linarith
    have : √lam * S ≤ 2 := by nlinarith
    nlinarith [norm_nonneg P]


/-! ### `casinh` on the right half-plane -/

lemma sq_add_one_mem_slitPlane {w : ℂ} (hw : 0 < w.re) : w ^ 2 + 1 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    have : (w ^ 2 + 1).re = w.re ^ 2 - w.im ^ 2 + 1 := by simp [sq]
    rw [this, him]; nlinarith [sq_nonneg w.re]
  · right
    have : (w ^ 2 + 1).im = 2 * w.re * w.im := by simp [sq]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') him

lemma re_csqrt1_pos {w : ℂ} (hw : 0 < w.re) : 0 < (csqrt1 w).re := by
  unfold csqrt1
  rw [Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  have hs := sq_add_one_mem_slitPlane hw
  rw [mem_slitPlane_iff_arg] at hs
  have h1 := Complex.neg_pi_lt_arg (w ^ 2 + 1)
  have h2 : Complex.arg (w ^ 2 + 1) < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) hs.1
  have him : (Complex.log (w ^ 2 + 1) / 2).im = Complex.arg (w ^ 2 + 1) / 2 := by
    rw [Complex.div_ofNat_im, Complex.log_im]
  rw [him]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith

lemma csqrt1_sq {w : ℂ} (hw : 0 < w.re) : csqrt1 w ^ 2 = w ^ 2 + 1 := by
  unfold csqrt1
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log (slitPlane_ne_zero (sq_add_one_mem_slitPlane hw))]

lemma add_csqrt1_mem_slitPlane {w : ℂ} (hw : 0 < w.re) : w + csqrt1 w ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left
  rw [Complex.add_re]
  linarith [re_csqrt1_pos hw]

/-- `casinh` is complex differentiable on the right half-plane. -/
lemma differentiableAt_casinh {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ casinh w := by
  have h1 : DifferentiableAt ℂ (fun u : ℂ => u ^ 2 + 1) w := by fun_prop
  have h2 : DifferentiableAt ℂ csqrt1 w :=
    ((h1.clog (sq_add_one_mem_slitPlane hw)).div_const 2).cexp
  exact (differentiableAt_id.add h2).clog (add_csqrt1_mem_slitPlane hw)

lemma abs_log_le_eight {r : ℝ} (h1 : 1 / 9 ≤ r) (h2 : r ≤ 9) : |Real.log r| ≤ 8 := by
  have hr : 0 < r := by linarith
  rw [abs_le]; constructor
  · have := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at this
    have : r⁻¹ ≤ 9 := by
      rw [inv_le_comm₀ hr (by norm_num)]; linarith
    linarith
  · linarith [Real.log_le_sub_one_of_pos hr]

/-- `‖casinh w‖ ≤ 8 + π` for `Re w > 0`, `‖w‖ ≤ 4`. -/
lemma norm_casinh_le {w : ℂ} (hw : 0 < w.re) (hb : ‖w‖ ≤ 4) : ‖casinh w‖ ≤ 8 + Real.pi := by
  set s := csqrt1 w
  have hs2 : s ^ 2 = w ^ 2 + 1 := csqrt1_sq hw
  have hsn : ‖s‖ ≤ 5 := by
    have h : ‖s‖ ^ 2 ≤ 25 := by
      rw [← norm_pow, hs2]
      calc ‖w ^ 2 + 1‖ ≤ ‖w ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖w‖ ^ 2 + 1 := by rw [norm_pow, norm_one]
        _ ≤ 25 := by nlinarith [norm_nonneg w]
    nlinarith [norm_nonneg s]
  have hprod : (w + s) * (s - w) = 1 := by
    have : (w + s) * (s - w) = s ^ 2 - w ^ 2 := by ring
    rw [this, hs2]; ring
  have hup : ‖w + s‖ ≤ 9 := le_trans (norm_add_le _ _) (by linarith)
  have hup' : ‖s - w‖ ≤ 9 := le_trans (norm_sub_le _ _) (by linarith)
  have hlow : 1 / 9 ≤ ‖w + s‖ := by
    have h := congrArg norm hprod
    rw [norm_mul, norm_one] at h
    have hpos : 0 < ‖s - w‖ := by
      rcases (norm_nonneg (s - w)).lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h; simp at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 9)]
    nlinarith [norm_nonneg (w + s)]
  unfold casinh
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  rw [Complex.log_re, Complex.log_im]
  exact add_le_add (abs_log_le_eight hlow hup) (Complex.abs_arg_le_pi _)

/-! ### Main results for `λ = λ_c(d)` -/

lemma etaD_pos {d : ℕ} (hd : 2 ≤ d) : 0 < etaD d := by
  unfold etaD
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  positivity

lemma etaD_le {d : ℕ} (hd : 2 ≤ d) : etaD d ≤ 1 / 8 := by
  unfold etaD
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma four_etaD_mul {d : ℕ} (hd : 2 ≤ d) : 4 * etaD d * d = 1 := by
  unfold etaD
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  field_simp

lemma isOpen_strip (η : ℝ) : IsOpen (strip η) := by
  have : strip η = (fun ζ : ℂ => |ζ.im|) ⁻¹' Set.Iio η := rfl
  rw [this]
  exact isOpen_Iio.preimage (by fun_prop)

lemma isOpen_stripPi (k : ℕ) (η : ℝ) : IsOpen (stripPi k η) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_strip η

lemma arg_re_pos_norm_le {d : ℕ} (hd : 2 ≤ d) {z : Fin d → ℂ} (hz : z ∈ stripPi d (etaD d)) :
    0 < ((Real.sqrt (lamC d) : ℂ) * ∏ i, csech (z i)).re ∧
      ‖(Real.sqrt (lamC d) : ℂ) * ∏ i, csech (z i)‖ ≤ 4 :=
  re_pos_and_norm_le (etaD_pos hd).le (by linarith [etaD_le hd]) (four_etaD_mul hd).le
    (lamC_pos hd) (sqrt_lamC_le_two hd) hz

/-- **Holomorphic extension of `F`** (target (a)): the complex extension `angFc (lamC d)` is
complex differentiable on the open product of strips `{z : ∀ i, |Im z_i| < 1/(4d)}`. -/
theorem differentiableOn_angFc {d : ℕ} (hd : 2 ≤ d) :
    DifferentiableOn ℂ (angFc (lamC d) (k := d)) (stripPi d (etaD d)) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hzi : ∀ i, |(z i).im| ≤ 1 / 2 := fun i =>
    (le_of_lt (hz i (Set.mem_univ i))).trans (by linarith [etaD_le hd])
  have hP : DifferentiableAt ℂ (fun z : Fin d → ℂ => ∏ i, csech (z i)) z := by
    classical
    have := HasFDerivAt.finsetProd (u := Finset.univ) (x := z)
      (g := fun i (z : Fin d → ℂ) => csech (z i))
      (fun i _ => (((differentiableAt_apply i z).ccosh.inv
        (cosh_ne_zero_of_abs_im_le (z i) (hzi i))).hasFDerivAt))
    exact this.differentiableAt
  have hw := (arg_re_pos_norm_le hd hz).1
  exact (differentiableAt_casinh hw).comp z (hP.const_mul _)

/-- **Uniform bound** (target (a)): `‖angFc (lamC d) z‖ ≤ 8 + π` on the strip product. -/
theorem norm_angFc_le {d : ℕ} (hd : 2 ≤ d) {z : Fin d → ℂ} (hz : z ∈ stripPi d (etaD d)) :
    ‖angFc (lamC d) z‖ ≤ 8 + Real.pi :=
  norm_casinh_le (arg_re_pos_norm_le hd hz).1 (arg_re_pos_norm_le hd hz).2

/-- Real points lie in the strip product. -/
lemma ofReal_mem_stripPi {k : ℕ} {η : ℝ} (hη : 0 < η) (y : Fin k → ℝ) :
    (fun i => (y i : ℂ)) ∈ stripPi k η := fun i _ => by
  show |((y i : ℂ)).im| < η
  simpa using hη

end CriticalCounting.Nonlinear

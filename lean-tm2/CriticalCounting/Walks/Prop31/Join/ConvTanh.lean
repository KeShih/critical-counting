import CriticalCounting.Walks.Prop31.Join.Convert
import CriticalCounting.Walks.Prop31.FC.MLifted
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Join/ConvTanh: the lifted divided difference `m̃` is close to `m` (B3 S8.33(c), first half)

Paper (§8, end): "Disjoint contours and (eq:trial) bound the lifted conversion factors."

Part of the discharge of `ConvBound` (`Convert.lean`) in lane L7's setting (lifts
`liftCLM Ψ g = Ψ ∘ diag g ∘ Ψ⁻¹` on `EuclideanSpace ℂ ι`); the second half is `ConvLift.lean`.

* `mDiv_eq_integral`: `m(Y,Y') = −2 ∫₀¹ tanh(Y + (Y'−Y)s) ds`.
* `cosh_re_pos`, `diffOn_tanh`: complex `tanh` is holomorphic on the strip `|Im| < 1`.
* `tanh_fc`: L7's single-box FC.8 (`lifted_fun_bounds_uniform`) for `κ = tanh` on `[0, A]`.
* `inner_D`, `norm_D_integral_le`: `‖lift(G) − diag(G)‖ ≤ B` passes to the average `∫₀¹ G s ds`
  (tested against vectors; only scalar interval integrals of finite sums).
* **`mlift_close`**: `∃ C γ₀ > 0` (depending on `A` only), for all `ι`, `Ψ`, `Y¹, Y²` with values in
  `[0, A]` and `‖liftCLM Ψ Y^i − diag Y^i‖ ≤ γ ≤ γ₀`: `‖m̃ − m‖ ≤ 2Cγ` (`m = m(Y¹, Y²)`).

This avoids two-variable holomorphy: `m̃ − m` is the average over `s` of
`tanh(Z̃_s) − tanh(Z_s)`, `Z_s = (1−s)Y¹ + sY²` (one variable).

## Deviations

* Constants are existential (L7's compactness-based FC.8).
-/

noncomputable section

set_option linter.unusedSectionVars false

universe u

namespace CriticalCounting.Walks.Prop31.Join

open Finset FC
open scoped ComplexConjugate

/-! ### The integral form of the divided difference -/

lemma continuous_rtanh : Continuous Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

/-- `m(x₁, x₂) = −2 ∫₀¹ tanh(x₁ + (x₂ − x₁)s) ds`. -/
theorem mDiv_eq_integral (x₁ x₂ : ℝ) :
    mDiv x₁ x₂ = -2 * ∫ s in (0 : ℝ)..1, Real.tanh (x₁ + (x₂ - x₁) * s) := by
  by_cases h : x₁ = x₂
  · subst h; simp [mDiv]
  · have hc : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have h1 := intervalIntegral.integral_comp_add_mul Real.tanh hc x₁ (a := 0) (b := 1)
    have e1 : x₁ + (x₂ - x₁) * 0 = x₁ := by ring
    have e2 : x₁ + (x₂ - x₁) * 1 = x₂ := by ring
    rw [e1, e2, smul_eq_mul] at h1
    have h2 : ∫ t in x₁..x₂, Real.tanh t = Real.log (Real.cosh x₂) - Real.log (Real.cosh x₁) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_logcosh t)
        (continuous_rtanh.intervalIntegrable _ _)
    rw [h1, h2, mDiv, if_neg h, ell, ell]
    field_simp
    ring

/-! ### Complex `tanh` on a strip -/

lemma cosh_re_pos {z : ℂ} (hz : |z.im| < 1) : 0 < (Complex.cosh z).re := by
  have hz' : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hpi : 1 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hcos : 0 < Real.cos z.im :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hz).1], by linarith [(abs_lt.mp hz).2]⟩
  rw [hz', Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, mul_one]
  have := Real.cosh_pos z.re
  nlinarith

lemma cosh_ne_zero_strip {z : ℂ} (hz : |z.im| < 1) : Complex.cosh z ≠ 0 := fun h => by
  have := cosh_re_pos hz; rw [h] at this; simp at this

/-- The strip `|Im ζ₀| < 1` in `ℂ¹`. -/
def stripU : Set (Fin 1 → ℂ) := {ζ | |(ζ 0).im| < 1}

lemma isOpen_stripU : IsOpen stripU :=
  isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 0)))
    continuous_const

lemma diffOn_tanh : DifferentiableOn ℂ (fun ζ : Fin 1 → ℂ => Complex.tanh (ζ 0)) stripU := by
  intro ζ hζ
  apply DifferentiableAt.differentiableWithinAt
  have h0 : DifferentiableAt ℂ (fun ζ : Fin 1 → ℂ => ζ 0) ζ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).differentiableAt
  have e : (fun ζ : Fin 1 → ℂ => Complex.tanh (ζ 0))
      = fun ζ => Complex.sinh (ζ 0) * (Complex.cosh (ζ 0))⁻¹ := by
    funext ζ; rw [Complex.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
  rw [e]
  exact h0.csinh.mul (h0.ccosh.inv (cosh_ne_zero_strip hζ))

/-- **FC.8 for `tanh`** (one variable, range `[0, A]`). -/
lemma tanh_fc {A : ℝ} (hA : 0 ≤ A) :
    ∃ C > 0, ∃ γ₀ > 0, ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      (Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι) (Z : ι → ℝ) (γ : ℝ), 0 ≤ γ → γ ≤ γ₀ →
      (∀ a, Z a ∈ Set.Icc 0 A) →
      ‖liftCLM Ψ (fun a => (Z a : ℂ)) - diagCLM (fun a => (Z a : ℂ))‖ ≤ γ →
      ‖liftCLM Ψ (fun a => ((Real.tanh (Z a) : ℝ) : ℂ)) -
          diagCLM (fun a => ((Real.tanh (Z a) : ℝ) : ℂ))‖ ≤ C * γ := by
  obtain ⟨C, hC, γ₀, hγ₀, h⟩ := lifted_fun_bounds_uniform (N := 1) (lo := fun _ => 0)
    (hi := fun _ => A) (fun _ => hA) isOpen_stripU
    (fun x _ => by simp [stripU]) diffOn_tanh
  refine ⟨C, hC, γ₀, hγ₀, fun Ψ Z γ hγ0 hγ hZ hzw => ?_⟩
  have := (h Ψ (fun _ => Z) (fun _ a => (Z a : ℂ)) γ hγ0 hγ (fun _ a => hZ a)
    (fun _ => hzw)).2
  simpa [Complex.ofReal_tanh] using this

/-! ### Averaging lifted differences over a parameter -/

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℂ ι

/-- The coefficient of `g a` in `⟪v, (lift g − diag g) u⟫`. -/
def cD (Ψ : E ≃L[ℂ] E) (u v : E) (a : ι) : ℂ :=
  conj ((ContinuousLinearMap.adjoint (Ψ : E →L[ℂ] E) v) a) * (Ψ.symm u) a - conj (v a) * u a

lemma inner_D (Ψ : E ≃L[ℂ] E) (g : ι → ℂ) (u v : E) :
    inner ℂ v ((liftCLM Ψ g - diagCLM g) u) = ∑ a, cD Ψ u v a * g a := by
  rw [show (liftCLM Ψ g - diagCLM g) u = liftCLM Ψ g u - diagCLM g u from rfl, inner_sub_right, inner_liftCLM, PiLp.inner_apply,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [diagCLM_apply, RCLike.inner_apply, cD]
  ring

/-- If `‖lift(G s) − diag(G s)‖ ≤ B` for `s ∈ [0,1]`, the same holds for the average `∫₀¹ G s ds`. -/
theorem norm_D_integral_le (Ψ : E ≃L[ℂ] E) (G : ℝ → ι → ℂ) (hG : ∀ a, Continuous fun s => G s a)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖liftCLM Ψ (G s) - diagCLM (G s)‖ ≤ B) :
    ‖liftCLM Ψ (fun a => ∫ s in (0 : ℝ)..1, G s a) - diagCLM (fun a => ∫ s in (0 : ℝ)..1, G s a)‖
      ≤ B := by
  refine opNorm_le_of_inner_le hB0 fun u v => ?_
  rw [inner_D]
  have e : ∑ a, cD Ψ u v a * ∫ s in (0 : ℝ)..1, G s a
      = ∫ s in (0 : ℝ)..1, inner ℂ v ((liftCLM Ψ (G s) - diagCLM (G s)) u) := by
    simp_rw [inner_D, ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finsetSum]
    intro a _
    exact (continuous_const.mul (hG a)).intervalIntegrable _ _
  rw [e]
  calc ‖∫ s in (0 : ℝ)..1, inner ℂ v ((liftCLM Ψ (G s) - diagCLM (G s)) u)‖
      ≤ (B * ‖v‖ * ‖u‖) * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    _ = B * ‖v‖ * ‖u‖ := by simp
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one] at hs; exact ⟨hs.1.le, hs.2⟩
  calc ‖inner ℂ v ((liftCLM Ψ (G s) - diagCLM (G s)) u)‖
      ≤ ‖v‖ * ‖(liftCLM Ψ (G s) - diagCLM (G s)) u‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (B * ‖u‖) := mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hB s hs') (norm_nonneg _))) (norm_nonneg _)
    _ = B * ‖v‖ * ‖u‖ := by ring

/-! ### Closeness of the lifted divided difference -/

/-- The lift of the symbol `cx` of a convex combination. -/
lemma lift_comb (Ψ : E ≃L[ℂ] E) (Y₁ Y₂ : ι → ℝ) (s : ℝ) :
    liftCLM Ψ (fun a => ((Y₁ a + (Y₂ a - Y₁ a) * s : ℝ) : ℂ))
      = ((1 - s : ℝ) : ℂ) • liftCLM Ψ (fun a => (Y₁ a : ℂ)) + (s : ℂ) • liftCLM Ψ (fun a => (Y₂ a : ℂ)) := by
  rw [← liftCLM_smul, ← liftCLM_smul, ← liftCLM_add]
  congr 1; funext a; push_cast; ring

/-- **`m̃` is close to `m`**: `‖lift(m(Y¹,Y²)) − diag(m(Y¹,Y²))‖ ≤ 2 C_t γ`. -/
theorem mlift_close {A : ℝ} (hA : 0 ≤ A) :
    ∃ C > 0, ∃ γ₀ > 0, ∀ {ι' : Type u} [Fintype ι'] [DecidableEq ι']
      (Ψ : EuclideanSpace ℂ ι' ≃L[ℂ] EuclideanSpace ℂ ι') (Y₁ Y₂ : ι' → ℝ) (γ : ℝ), 0 ≤ γ → γ ≤ γ₀ →
      (∀ a, Y₁ a ∈ Set.Icc 0 A) → (∀ a, Y₂ a ∈ Set.Icc 0 A) →
      ‖liftCLM Ψ (fun a => (Y₁ a : ℂ)) - diagCLM (fun a => (Y₁ a : ℂ))‖ ≤ γ →
      ‖liftCLM Ψ (fun a => (Y₂ a : ℂ)) - diagCLM (fun a => (Y₂ a : ℂ))‖ ≤ γ →
      ‖liftCLM Ψ (fun a => ((mDiv (Y₁ a) (Y₂ a) : ℝ) : ℂ)) -
          diagCLM (fun a => ((mDiv (Y₁ a) (Y₂ a) : ℝ) : ℂ))‖ ≤ 2 * C * γ := by
  obtain ⟨C, hC, γ₀, hγ₀, h⟩ := tanh_fc.{u} hA
  refine ⟨C, hC, γ₀, hγ₀, fun {ι'} _ _ Ψ Y₁ Y₂ γ hγ0 hγ h₁ h₂ hc₁ hc₂ => ?_⟩
  set G : ℝ → ι' → ℂ := fun s a => ((Real.tanh (Y₁ a + (Y₂ a - Y₁ a) * s) : ℝ) : ℂ) with hGdef
  have hsym : (fun a => ((mDiv (Y₁ a) (Y₂ a) : ℝ) : ℂ))
      = fun a => (-2 : ℂ) * (fun a => ∫ s in (0 : ℝ)..1, G s a) a := by
    funext a
    rw [mDiv_eq_integral, hGdef]
    simp only
    rw [intervalIntegral.integral_ofReal]
    push_cast; ring
  have hdiag : diagCLM (fun a => (-2 : ℂ) * (fun a => ∫ s in (0 : ℝ)..1, G s a) a)
      = (-2 : ℂ) • diagCLM (fun a => ∫ s in (0 : ℝ)..1, G s a) := by
    rw [← liftCLM_refl, ← liftCLM_refl, liftCLM_smul]
  rw [hsym, liftCLM_smul, hdiag,
    show ∀ X Y : EuclideanSpace ℂ ι' →L[ℂ] EuclideanSpace ℂ ι', (-2 : ℂ) • X - (-2 : ℂ) • Y = (-2 : ℂ) • (X - Y) from
      fun X Y => (smul_sub _ _ _).symm, norm_smul]
  have hcont : ∀ a, Continuous fun s => G s a := fun a => by
    simp only [hGdef]
    exact Complex.continuous_ofReal.comp
      (continuous_rtanh.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hB := norm_D_integral_le Ψ G hcont (B := C * γ) (by positivity) fun s hs => by
    refine h Ψ (fun a => Y₁ a + (Y₂ a - Y₁ a) * s) γ hγ0 hγ (fun a => ?_) ?_
    · obtain ⟨a1, a2⟩ := h₁ a; obtain ⟨b1, b2⟩ := h₂ a
      constructor <;> nlinarith [hs.1, hs.2]
    · rw [lift_comb]
      have hd : diagCLM (fun a => ((Y₁ a + (Y₂ a - Y₁ a) * s : ℝ) : ℂ))
          = ((1 - s : ℝ) : ℂ) • diagCLM (fun a => (Y₁ a : ℂ))
            + (s : ℂ) • diagCLM (fun a => (Y₂ a : ℂ)) := by
        rw [← liftCLM_refl, lift_comb, liftCLM_refl, liftCLM_refl]
      rw [hd]
      have e : ((1 - s : ℝ) : ℂ) • liftCLM Ψ (fun a => (Y₁ a : ℂ)) +
            (s : ℂ) • liftCLM Ψ (fun a => (Y₂ a : ℂ)) -
          (((1 - s : ℝ) : ℂ) • diagCLM (fun a => (Y₁ a : ℂ)) + (s : ℂ) • diagCLM (fun a => (Y₂ a : ℂ)))
          = ((1 - s : ℝ) : ℂ) • (liftCLM Ψ (fun a => (Y₁ a : ℂ)) - diagCLM (fun a => (Y₁ a : ℂ)))
            + (s : ℂ) • (liftCLM Ψ (fun a => (Y₂ a : ℂ)) - diagCLM (fun a => (Y₂ a : ℂ))) := by
        rw [smul_sub, smul_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
      nlinarith [hs.1, hs.2]
  have : ‖(-2 : ℂ)‖ = 2 := by simp
  rw [this]
  linarith

end CriticalCounting.Walks.Prop31.Join

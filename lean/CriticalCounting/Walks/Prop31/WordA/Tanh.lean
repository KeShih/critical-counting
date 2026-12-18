import CriticalCounting.Walks.Prop31.WordA.NodeBd

/-!
# Walks Prop 3.1, lane L16: the lifted divided difference of `ℓ` near neutrality (B4.2.4, part 1)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, (eq:cancel)):

> The conversion factors `e^{−h(X)} ∫_0^1 ℓ'((1−s)Y⁰ + sY¹) ds` are bounded on the tube, and equal
> `ℓ'(y_*)` at neutrality.

Blueprint B4.2.4 (2)–(3): "`c(X) − c_*` is an analytic function [...] vanishing at `X = 0`:
first-order Taylor with integral coefficients [...] lifted `= Σ_k Γ̃_k X̃_k` (same-sign commutation),
`‖Γ̃_k‖ ≤ P`. And `‖X̃_k Z‖ ≤ ‖X_k Z‖ + ‖(X̃_k − X_k)Z‖`."

Here the factor `m = ℓ'`-average (L9's `mDiv`). Writing `tanh z − tanh y_* = T(z)(z − y_*)` with
`T = dslope tanh y_*` (holomorphic on the strip `|Im z| < 1`, Mathlib's removable singularity),
`m(Y⁰,Y¹) − m_* = −2 ∫_0^1 T(Y_s)(Y_s − y_*) ds`, `Y_s = Y⁰ + s(Y¹ − Y⁰)`, and each lifted
integrand is `T̃_s (Ỹ_s − y_*)` (algebra homomorphism, same similarity); `‖T̃_s‖ ≤ K_T` by FC.8 on
the fixed tube `[0,2] × [−1/2, 1/2]`.

## Main statements
* `Tz`, `diffOn_Tz`, `exists_MT` (fixed bound on the tube by compactness), `lift_Tz_le`.
* `norm_lift_integral_apply_le`: `‖(∫_0^1 G_s ds)~ w‖ ≤ B` if `‖G̃_s w‖ ≤ B` for `s ∈ [0,1]`.
* **`mdiv_star_apply_le`** (K1): `‖(m̃ − m_*) w‖ ≤ 2K_T (‖|X| w‖ + ‖(Ỹ⁰ − Y⁰)w‖ + ‖(Ỹ¹ − Y¹)w‖)`,
  `|X| = |Y⁰ − y_*| + |Y¹ − y_*|`, for inputs in `[0,2]` within `γ ≤ 1/4`.

## Deviations
`K_T` is a fixed existential constant (compactness of the fixed tube), as in L8's `HoloTube`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Complex Set Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.Prop31.FC CriticalCounting.Walks.Prop31.Sec8.Holo

/-! ### `T = dslope tanh y_*` -/

/-- The strip `|Im z| < 1`. -/
def strip1 : Set ℂ := {z | |z.im| < 1}

lemma isOpen_strip1 : IsOpen strip1 :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma diffOn_tanh_strip : DifferentiableOn ℂ Complex.tanh strip1 := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have e : Complex.tanh = fun z => Complex.sinh z * (Complex.cosh z)⁻¹ := by
    funext z; rw [Complex.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
  rw [e]
  exact (Complex.differentiable_sinh z).mul
    ((Complex.differentiable_cosh z).inv (Join.cosh_ne_zero_strip hz))

variable (d : ℕ)

/-- `T(z) = (tanh z − tanh y_*)/(z − y_*)`, `T(y_*) = sech² y_*`. -/
def Tz : ℂ → ℂ := dslope Complex.tanh (yStar d : ℂ)

lemma ystar_mem_strip1 : (yStar d : ℂ) ∈ strip1 := by simp [strip1]

lemma diffOn_Tz : DifferentiableOn ℂ (Tz d) strip1 :=
  (differentiableOn_dslope (isOpen_strip1.mem_nhds (ystar_mem_strip1 d))).2 diffOn_tanh_strip

lemma tanh_sub_eq (z : ℂ) : Complex.tanh z - Complex.tanh (yStar d) = Tz d z * (z - yStar d) := by
  rw [← sub_smul_dslope Complex.tanh (yStar d : ℂ) z, smul_eq_mul, mul_comm]; rfl

/-- `T` as a function of one input. -/
def kT (ζ : Fin 1 → ℂ) : ℂ := Tz d (ζ 0)

lemma diffOn_kT : DifferentiableOn ℂ (kT d) Join.stripU := by
  have hp : DifferentiableOn ℂ (fun ζ : Fin 1 → ℂ => ζ 0) Join.stripU :=
    (differentiable_apply 0).differentiableOn
  exact (diffOn_Tz d).comp hp fun ζ hζ => hζ

lemma polyRect_sub_stripU : polyRect (lo0 1) (hi2 1) (1 / 2) ⊆ Join.stripU := by
  intro ζ hζ
  obtain ⟨-, h1, h2⟩ := hζ 0
  show |(ζ 0).im| < 1
  rw [abs_lt]; constructor <;> linarith

lemma exists_MT : ∃ M, 0 ≤ M ∧ ∀ ζ ∈ polyRect (lo0 1) (hi2 1) (1 / 2), ‖kT d ζ‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_polyRect (lo0 1) (hi2 1) (1 / 2)
    ((diffOn_kT d).continuousOn.mono (polyRect_sub_stripU))
  exact ⟨max M 0, le_max_right _ _, fun ζ hζ => (hM ζ hζ).trans (le_max_left _ _)⟩

/-- The fixed bound of `T` on the tube. -/
def MT : ℝ := Classical.choose (exists_MT d)

lemma MT_nonneg : 0 ≤ MT d := (Classical.choose_spec (exists_MT d)).1

lemma norm_kT_le {ζ : Fin 1 → ℂ} (hζ : ζ ∈ polyRect (lo0 1) (hi2 1) (1 / 2)) :
    ‖kT d ζ‖ ≤ MT d := (Classical.choose_spec (exists_MT d)).2 ζ hζ

/-- `K_T = K₀ M_T` (fixed). -/
def KT : ℝ := K0 (lo0 1) (hi2 1) (1 / 2) * MT d

lemma KT_nonneg : 0 ≤ KT d :=
  mul_nonneg (K0_nonneg (by norm_num) (lo_le_hi2 1)) (MT_nonneg d)

variable {d}

section Lifted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℂ ι

/-- **FC.8 for `T`**: `‖T̃‖ ≤ K_T` for an input in `[0,2]` within `γ ≤ 1/4`. -/
lemma lift_Tz_le (Ψ : E ≃L[ℂ] E) {γ : ℝ} (hγ : γ ≤ 1 / 4) {Z : ι → ℝ} (hZ : InpOK Ψ γ Z) :
    ‖liftCLM Ψ (fun a => Tz d (Z a))‖ ≤ KT d := by
  have h := (lifted_fun_bounds Ψ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) (lo_le_hi2 1)
    (fun _ => Z) (fun _ a => (Z a : ℂ)) (fun _ a => by simpa [lo0, hi2] using hZ.mem a)
    (fun _ => hZ.close) Join.isOpen_stripU polyRect_sub_stripU (diffOn_kT d)
    (M := MT d) fun ζ hζ => norm_kT_le d
      (polyBdry_subset_polyRect (by norm_num) (lo_le_hi2 1) hζ)).1
  simpa [kT, KT] using h

/-- **Averaging over a parameter**: `‖(∫_0^1 G_s ds)~ w‖ ≤ B` if `‖G̃_s w‖ ≤ B` on `[0,1]`. -/
theorem norm_lift_integral_apply_le (Ψ : E ≃L[ℂ] E) (G : ℝ → ι → ℂ)
    (hG : ∀ a, Continuous fun s => G s a) (w : E) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ‖liftCLM Ψ (G s) w‖ ≤ B) :
    ‖liftCLM Ψ (fun a => ∫ s in (0 : ℝ)..1, G s a) w‖ ≤ B := by
  set z := liftCLM Ψ (fun a => ∫ s in (0 : ℝ)..1, G s a) w
  have hv : ∀ v : E, ‖inner ℂ v z‖ ≤ B * ‖v‖ := by
    intro v
    have e : inner ℂ v z = ∫ s in (0 : ℝ)..1, inner ℂ v (liftCLM Ψ (G s) w) := by
      simp only [z, inner_liftCLM]
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun a _ => ?_
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
      · intro a _
        exact ((continuous_const.mul ((hG a).mul continuous_const))).intervalIntegrable _ _
    rw [e]
    calc ‖∫ s in (0 : ℝ)..1, inner ℂ v (liftCLM Ψ (G s) w)‖ ≤ (B * ‖v‖) * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
            have hs' : s ∈ Icc (0 : ℝ) 1 := by
              rw [uIoc_of_le zero_le_one] at hs; exact ⟨hs.1.le, hs.2⟩
            calc ‖inner ℂ v (liftCLM Ψ (G s) w)‖ ≤ ‖v‖ * ‖liftCLM Ψ (G s) w‖ :=
                  norm_inner_le_norm _ _
              _ ≤ ‖v‖ * B := mul_le_mul_of_nonneg_left (hB s hs') (norm_nonneg _)
              _ = B * ‖v‖ := by ring
      _ = B * ‖v‖ := by simp
  have h1 := hv z
  have h2 : ‖z‖ ^ 2 ≤ ‖inner ℂ z z‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; exact RCLike.re_le_norm _
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · rw [← h0]; exact hB0
  · nlinarith

/-- `|X| = |Y⁰ − y_*| + |Y¹ − y_*|` as a diagonal symbol. -/
def absX (d : ℕ) (Y0 Y1 : ι → ℝ) : ι → ℂ :=
  fun a => ((|Y0 a - yStar d| + |Y1 a - yStar d| : ℝ) : ℂ)

/-- The input error `‖(Ỹ − Y) w‖`. -/
def errA (Ψ : E ≃L[ℂ] E) (Y : ι → ℝ) (w : E) : ℝ :=
  ‖(liftCLM Ψ (fun a => (Y a : ℂ)) - diagCLM (fun a => (Y a : ℂ))) w‖

lemma errA_nonneg (Ψ : E ≃L[ℂ] E) (Y : ι → ℝ) (w : E) : 0 ≤ errA Ψ Y w := norm_nonneg _

/-- The convex combination of two inputs. -/
def comb (Y0 Y1 : ι → ℝ) (s : ℝ) : ι → ℝ := fun a => Y0 a + (Y1 a - Y0 a) * s

lemma comb_inp {Ψ : E ≃L[ℂ] E} {γ : ℝ} {Y0 Y1 : ι → ℝ} (h0 : InpOK Ψ γ Y0) (h1 : InpOK Ψ γ Y1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : InpOK Ψ γ (comb Y0 Y1 s) where
  mem a := by
    obtain ⟨a1, a2⟩ := h0.mem a; obtain ⟨b1, b2⟩ := h1.mem a
    simp only [comb]
    constructor <;> nlinarith [hs.1, hs.2]
  close := by
    have e := Join.lift_comb Ψ Y0 Y1 s
    have hd : diagCLM (fun a => ((Y0 a + (Y1 a - Y0 a) * s : ℝ) : ℂ))
        = ((1 - s : ℝ) : ℂ) • diagCLM (fun a => (Y0 a : ℂ))
          + (s : ℂ) • diagCLM (fun a => (Y1 a : ℂ)) := by
      rw [← liftCLM_refl, Join.lift_comb, liftCLM_refl, liftCLM_refl]
    simp only [comb]
    rw [e, hd]
    have e2 : ((1 - s : ℝ) : ℂ) • liftCLM Ψ (fun a => (Y0 a : ℂ)) +
          (s : ℂ) • liftCLM Ψ (fun a => (Y1 a : ℂ)) -
        (((1 - s : ℝ) : ℂ) • diagCLM (fun a => (Y0 a : ℂ)) + (s : ℂ) • diagCLM (fun a => (Y1 a : ℂ)))
        = ((1 - s : ℝ) : ℂ) • (liftCLM Ψ (fun a => (Y0 a : ℂ)) - diagCLM (fun a => (Y0 a : ℂ)))
          + (s : ℂ) • (liftCLM Ψ (fun a => (Y1 a : ℂ)) - diagCLM (fun a => (Y1 a : ℂ))) := by
      rw [smul_sub, smul_sub]; abel
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
    nlinarith [hs.1, hs.2, h0.close, h1.close]

/-- The lifted `(Y_s − y_*)` applied to `w` is the diagonal part plus the input errors. -/
lemma comb_off_apply_le (Ψ : E ≃L[ℂ] E) (Y0 Y1 : ι → ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (w : E) :
    ‖liftCLM Ψ (fun a => ((comb Y0 Y1 s a : ℝ) : ℂ) - (yStar d : ℂ)) w‖ ≤
      ‖diagCLM (absX d Y0 Y1) w‖ + errA Ψ Y0 w + errA Ψ Y1 w := by
  have hsplit : liftCLM Ψ (fun a => ((comb Y0 Y1 s a : ℝ) : ℂ) - (yStar d : ℂ)) =
      diagCLM (fun a => ((comb Y0 Y1 s a : ℝ) : ℂ) - (yStar d : ℂ)) +
        (((1 - s : ℝ) : ℂ) • (liftCLM Ψ (fun a => (Y0 a : ℂ)) - diagCLM (fun a => (Y0 a : ℂ)))
          + (s : ℂ) • (liftCLM Ψ (fun a => (Y1 a : ℂ)) - diagCLM (fun a => (Y1 a : ℂ)))) := by
    have e1 : (fun a => ((comb Y0 Y1 s a : ℝ) : ℂ) - (yStar d : ℂ)) =
        fun a => ((comb Y0 Y1 s a : ℝ) : ℂ) + (-(yStar d : ℂ)) := by funext a; ring
    rw [e1, liftCLM_add, diagCLM_add, liftCLM_const, diagCLM_const]
    simp only [comb]
    rw [Join.lift_comb]
    have hd : diagCLM (fun a => ((Y0 a + (Y1 a - Y0 a) * s : ℝ) : ℂ))
        = ((1 - s : ℝ) : ℂ) • diagCLM (fun a => (Y0 a : ℂ))
          + (s : ℂ) • diagCLM (fun a => (Y1 a : ℂ)) := by
      rw [← liftCLM_refl, Join.lift_comb, liftCLM_refl, liftCLM_refl]
    rw [hd, smul_sub, smul_sub]; abel
  rw [hsplit, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, add_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_diagCLM_apply_le_of_le zero_le_one (fun a => ?_) w).trans (by rw [one_mul])
    simp only [absX, comb, one_mul]
    rw [show ((Y0 a + (Y1 a - Y0 a) * s : ℝ) : ℂ) - (yStar d : ℂ) =
        ((Y0 a + (Y1 a - Y0 a) * s - yStar d : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ |Y0 a - yStar d| + |Y1 a - yStar d|)]
    have e : Y0 a + (Y1 a - Y0 a) * s - yStar d =
        (1 - s) * (Y0 a - yStar d) + s * (Y1 a - yStar d) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
      abs_of_nonneg hs.1]
    nlinarith [hs.1, hs.2, abs_nonneg (Y0 a - yStar d), abs_nonneg (Y1 a - yStar d)]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
    have := errA_nonneg Ψ Y0 w
    have := errA_nonneg Ψ Y1 w
    unfold errA at *
    nlinarith [hs.1, hs.2]

/-- `m_* = ℓ'(y_*) = −2 tanh y_*`. -/
def mStar (d : ℕ) : ℂ := -2 * Complex.tanh (yStar d)

/-- `m(Y⁰,Y¹) − m_* = −2 ∫_0^1 T(Y_s)(Y_s − y_*) ds` pointwise. -/
lemma mdiv_sub_eq (y0 y1 : ℝ) :
    ((Join.mDiv y0 y1 : ℝ) : ℂ) - mStar d = -2 * ∫ s in (0 : ℝ)..1,
      Tz d ((y0 + (y1 - y0) * s : ℝ) : ℂ) * (((y0 + (y1 - y0) * s : ℝ) : ℂ) - yStar d) := by
  have hc : Continuous fun s : ℝ => Complex.tanh ((y0 + (y1 - y0) * s : ℝ) : ℂ) := by
    have : (fun s : ℝ => Complex.tanh ((y0 + (y1 - y0) * s : ℝ) : ℂ)) =
        fun s => ((Real.tanh (y0 + (y1 - y0) * s) : ℝ) : ℂ) := by
      funext s; rw [Complex.ofReal_tanh]
    rw [this]
    exact Complex.continuous_ofReal.comp
      (Join.continuous_rtanh.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have e1 : ((Join.mDiv y0 y1 : ℝ) : ℂ) =
      -2 * ∫ s in (0 : ℝ)..1, Complex.tanh ((y0 + (y1 - y0) * s : ℝ) : ℂ) := by
    rw [Join.mDiv_eq_integral]
    push_cast
    rw [← intervalIntegral.integral_ofReal]
    congr 2; funext s; push_cast; rfl
  have e2 : ∫ s in (0 : ℝ)..1, Tz d ((y0 + (y1 - y0) * s : ℝ) : ℂ) *
      (((y0 + (y1 - y0) * s : ℝ) : ℂ) - yStar d) =
      ∫ s in (0 : ℝ)..1, (Complex.tanh ((y0 + (y1 - y0) * s : ℝ) : ℂ) - Complex.tanh (yStar d)) := by
    congr 1; funext s; rw [tanh_sub_eq]
  rw [e2, intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    e1, intervalIntegral.integral_const, mStar]
  simp only [sub_zero, one_smul]
  ring

/-- **(K1)**: `‖(m̃ − m_*) w‖ ≤ 2K_T (‖|X| w‖ + ‖(Ỹ⁰ − Y⁰)w‖ + ‖(Ỹ¹ − Y¹)w‖)`. -/
theorem mdiv_star_apply_le (Ψ : E ≃L[ℂ] E) {γ : ℝ} (hγ : γ ≤ 1 / 4) {Y0 Y1 : ι → ℝ}
    (h0 : InpOK Ψ γ Y0) (h1 : InpOK Ψ γ Y1) (w : E) :
    ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ) - mStar d) w‖ ≤
      2 * KT d * (‖diagCLM (absX d Y0 Y1) w‖ + errA Ψ Y0 w + errA Ψ Y1 w) := by
  set G : ℝ → ι → ℂ := fun s a => Tz d ((comb Y0 Y1 s a : ℝ) : ℂ) *
    (((comb Y0 Y1 s a : ℝ) : ℂ) - yStar d) with hGdef
  have heq : (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ) - mStar d) =
      fun a => (-2 : ℂ) * ∫ s in (0 : ℝ)..1, G s a := by
    funext a; rw [mdiv_sub_eq]; rfl
  have hGc : ∀ a, Continuous fun s => G s a := by
    intro a
    have hcomb : Continuous fun s : ℝ => ((comb Y0 Y1 s a : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul continuous_id))
    have hT : ContinuousOn (Tz d) strip1 := (diffOn_Tz d).continuousOn
    refine (hT.comp_continuous hcomb fun s => ?_).mul (hcomb.sub continuous_const)
    simp [strip1]
  have hB0 : 0 ≤ KT d * (‖diagCLM (absX d Y0 Y1) w‖ + errA Ψ Y0 w + errA Ψ Y1 w) :=
    mul_nonneg (KT_nonneg d) (by have := errA_nonneg Ψ Y0 w; have := errA_nonneg Ψ Y1 w; positivity)
  have hint := norm_lift_integral_apply_le Ψ G hGc w hB0 fun s hs => by
    have hsplit : liftCLM Ψ (G s) = liftCLM Ψ (fun a => Tz d ((comb Y0 Y1 s a : ℝ) : ℂ)) *
        liftCLM Ψ (fun a => ((comb Y0 Y1 s a : ℝ) : ℂ) - (yStar d : ℂ)) := by
      rw [← liftCLM_mul]
    rw [hsplit, ContinuousLinearMap.mul_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (lift_Tz_le Ψ hγ (comb_inp h0 h1 hs)) (comb_off_apply_le Ψ Y0 Y1 hs w)
      (norm_nonneg _) (KT_nonneg d)
  rw [heq, liftCLM_smul, ContinuousLinearMap.smul_apply, norm_smul]
  have : ‖(-2 : ℂ)‖ = 2 := by simp
  rw [this]
  linarith

end Lifted

end CriticalCounting.Walks.Prop31.WordA

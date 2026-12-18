import CriticalCounting.Walks.Prop31.Sec8.HoloTube
import CriticalCounting.Walks.Prop31.Sec8.Factors
import CriticalCounting.Walks.Prop31.Sec8.Power
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sec8/HoloK: the complex first-factor formula `K_i(v)` and real-extremum lemmas (S8.14(g))

Lane L8 (analytic inputs of §8). Paper (§8, "Two factors", tex 648–656):

> For a centered vector `v` set `K_i(v) = v_i + √(1-(1+η)E_i v_i²)` … The formulas are analytic
> on fixed tubes, with ordinary squares.

B3 S8.17 (pert): "`∂_v K_i(0) = e_i` (the root has zero derivative at `v = 0`)".

* `meanC`, `centerC` (complex `π`), `radC d v = 1 - (1+η) E_i v_i²`, `KC d v i = v_i + radC^{1/2}`
  (principal branch, ordinary squares);
* `sum_centerC`, `centerC_const`, `KC_zero` (`K_i(0) = 1`), `hasFDerivAt_KC_zero`
  (`DK_i(0) = proj_i`), `differentiableAt_KC`;
* real agreement: `centerC_ofReal`, `radC_ofReal`, `KC_ofReal` (`KC = Kf` when `rad ≥ 0`);
* `fderiv_eq_zero_of_real_max`: a complex-differentiable `f` that is real on real points and has
  a real local maximum at a real point has zero complex derivative there (S8.7(B): "a `C¹`
  function bounded above by a quadratic vanishing at an interior point has zero gradient");
* `mean_abs_rpow_sub_one_le`: `E_i |h_i^q - 1| ≤ √(Var h)` for tilts (`E h = 1`, `h ≥ 0`, `q ≤ 1`).

## Deviations

None.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting CriticalCounting.AngularLoss CriticalCounting.Walks.Prop31.FC

variable {d : ℕ}

/-- Complex slot mean. -/
def meanC (v : Fin d → ℂ) : ℂ := (d : ℂ)⁻¹ * ∑ k, v k

/-- Complex centering `π v = v - v̄ 𝟏`. -/
def centerC (v : Fin d → ℂ) : Fin d → ℂ := fun i => v i - meanC v

/-- The radicand `1 - (1+η) E_i v_i²` (ordinary squares). -/
def radC (d : ℕ) (v : Fin d → ℂ) : ℂ := 1 - (1 + (eta d : ℂ)) * meanC (fun k => v k ^ 2)

/-- `K_i(v) = v_i + √(radC v)` (principal branch). -/
def KC (d : ℕ) (v : Fin d → ℂ) (i : Fin d) : ℂ := v i + (radC d v) ^ (1 / 2 : ℂ)

lemma sum_centerC (hd : d ≠ 0) (v : Fin d → ℂ) : ∑ i, centerC v i = 0 := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp only [centerC, meanC, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma centerC_const (hd : d ≠ 0) (c : ℂ) : centerC (fun _ : Fin d => c) = 0 := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  funext i
  simp only [centerC, meanC, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Pi.zero_apply]
  field_simp
  ring

lemma radC_zero : radC d 0 = 1 := by simp [radC, meanC]

lemma KC_zero (i : Fin d) : KC d 0 i = 1 := by simp [KC, radC_zero]

lemma hasFDerivAt_radC_zero : HasFDerivAt (radC d) (0 : (Fin d → ℂ) →L[ℂ] ℂ) 0 := by
  have h1 : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt (fun v : Fin d → ℂ => v k ^ 2) (0 : (Fin d → ℂ) →L[ℂ] ℂ) 0 := by
    intro k _
    have := (hasFDerivAt_apply (𝕜 := ℂ) k (0 : Fin d → ℂ)).pow 2
    refine this.congr_fderiv ?_
    ext v; simp
  have h2 := ((HasFDerivAt.fun_sum h1).const_mul ((d : ℂ)⁻¹)).const_mul (1 + (eta d : ℂ))
  have h3 := h2.const_sub 1
  simp only [Finset.sum_const_zero, smul_zero, neg_zero] at h3
  exact h3

lemma hasFDerivAt_KC_zero (i : Fin d) :
    HasFDerivAt (fun v => KC d v i) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i)
      0 := by
  have hs : radC d 0 ∈ slitPlane := by rw [radC_zero]; exact one_mem_slitPlane
  have h1 := (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hs).hasDerivAt.comp_hasFDerivAt
    (0 : Fin d → ℂ) hasFDerivAt_radC_zero
  have h2 := (hasFDerivAt_apply (𝕜 := ℂ) i (0 : Fin d → ℂ)).add h1
  exact h2.congr_fderiv (by ext v; simp)

lemma differentiableAt_radC (v : Fin d → ℂ) : DifferentiableAt ℂ (radC d) v := by
  unfold radC meanC
  fun_prop

lemma differentiableAt_KC {v : Fin d → ℂ} (hv : radC d v ∈ slitPlane) (i : Fin d) :
    DifferentiableAt ℂ (fun v => KC d v i) v :=
  (differentiable_apply i v).add ((differentiableAt_radC v).cpow_const hv)

lemma continuous_radC (d : ℕ) : Continuous (radC d) :=
  continuous_iff_continuousAt.mpr fun v => (differentiableAt_radC v).continuousAt

lemma continuous_centerC : Continuous (centerC (d := d)) := by
  unfold centerC meanC; fun_prop

/-! ### Real points -/

lemma meanC_ofReal (v : Fin d → ℝ) : meanC (ofRealV v) = (slotAvg v : ℂ) := by
  simp [meanC, slotAvg, ofRealV, div_eq_inv_mul]

lemma centerC_ofReal (v : Fin d → ℝ) : centerC (ofRealV v) = ofRealV (Sec8.center v) := by
  funext i; simp [centerC, meanC_ofReal, Sec8.center, ofRealV]

lemma radC_ofReal (v : Fin d → ℝ) : radC d (ofRealV v) = (rad d v : ℂ) := by
  have : (fun k => ofRealV v k ^ 2) = ofRealV (fun k => v k ^ 2) := by
    funext k; simp [ofRealV]
  rw [radC, this, meanC_ofReal, rad]; push_cast; ring

lemma cpow_half_ofReal {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]; push_cast; ring_nf

/-- **Real agreement of `K`**: `KC d v i = Kf d v i` when `rad d v ≥ 0`. -/
theorem KC_ofReal {v : Fin d → ℝ} (hv : 0 ≤ rad d v) (i : Fin d) :
    KC d (ofRealV v) i = (Kf d v i : ℂ) := by
  rw [KC, radC_ofReal, cpow_half_ofReal hv, Kf]; simp [ofRealV]

/-! ### Real extrema of complex-differentiable functions -/

/-- The real embedding as a real-linear map. -/
def ofRealCLM' (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℂ) :=
  ContinuousLinearMap.pi fun l => Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)

lemma ofRealCLM'_apply {N : ℕ} (x : Fin N → ℝ) : ofRealCLM' N x = ofRealV x := by
  funext l; simp [ofRealCLM', ofRealV]

/-- **S8.7(B), abstract form.** If `f` is complex differentiable at the real point `a`, real on
real points near `a`, and `x ↦ f(x)` has a local maximum at `a` among real points, then
`Df(a) = 0`. -/
theorem fderiv_eq_zero_of_real_max {N : ℕ} {f : (Fin N → ℂ) → ℂ} {a : Fin N → ℝ}
    (hf : DifferentiableAt ℂ f (ofRealV a)) {g : (Fin N → ℝ) → ℝ}
    (hfg : ∀ᶠ x in nhds a, f (ofRealV x) = (g x : ℂ)) (hmax : IsLocalMax g a) :
    fderiv ℂ f (ofRealV a) = 0 := by
  set D := fderiv ℂ f (ofRealV a)
  set ι := ofRealCLM' N
  have hι : ∀ x, ι x = ofRealV x := ofRealCLM'_apply
  have hι' : HasFDerivAt (fun x : Fin N → ℝ => ofRealV x) ι a :=
    ι.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (hι x).symm)
  have hφ : HasFDerivAt (fun x => f (ofRealV x)) ((D.restrictScalars ℝ).comp ι) a :=
    (hf.hasFDerivAt.restrictScalars ℝ).comp a hι'
  have hre := Complex.reCLM.hasFDerivAt.comp a hφ
  have him := Complex.imCLM.hasFDerivAt.comp a hφ
  have hre' : HasFDerivAt g (Complex.reCLM.comp ((D.restrictScalars ℝ).comp ι)) a := by
    refine hre.congr_of_eventuallyEq ?_
    filter_upwards [hfg] with x hx
    simp [hx]
  have him' : HasFDerivAt (fun _ : Fin N → ℝ => (0 : ℝ))
      (Complex.imCLM.comp ((D.restrictScalars ℝ).comp ι)) a := by
    refine him.congr_of_eventuallyEq ?_
    filter_upwards [hfg] with x hx
    simp [hx]
  have h1 := hmax.hasFDerivAt_eq_zero hre'
  have h2 := him'.unique (hasFDerivAt_const (0 : ℝ) a)
  have hbasis : ∀ l, D (Pi.single l 1) = 0 := by
    intro l
    have e : ι (Pi.single l 1) = Pi.single l 1 := by
      rw [hι]; funext k; by_cases h : k = l
      · subst h; simp [ofRealV]
      · simp [ofRealV, Pi.single_eq_of_ne h]
    have r1 := congrArg (fun L => L (Pi.single l (1 : ℝ))) h1
    have r2 := congrArg (fun L => L (Pi.single l (1 : ℝ))) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', e,
      Complex.reCLM_apply, Complex.imCLM_apply, zero_apply] at r1 r2
    exact Complex.ext r1 r2
  ext v
  · simp only [zero_apply]
    have hv : v = ∑ l, v l • Pi.single l (1 : ℂ) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [map_smul, hbasis]

/-! ### Tilts -/

/-- `E_i |h_i^q - 1| ≤ √(Var h)` for a tilt (`E h = 1`, `h ≥ 0`) and `0 ≤ q ≤ 1`. -/
theorem mean_abs_rpow_sub_one_le (hd : 2 ≤ d) {h : Fin d → ℝ} (hm : slotAvg h = 1)
    (h0 : ∀ i, 0 ≤ h i) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (d : ℝ)⁻¹ * ∑ i, |h i ^ q - 1| ≤ √(Sec8.var h) := by
  have hd0 : (0 : ℝ) < d := Sec8.d_pos hd
  have h1 : ∑ i, |h i ^ q - 1| ≤ ∑ i, |h i - 1| :=
    Finset.sum_le_sum fun i _ => abs_rpow_sub_one_le hq0 hq1 (h0 i)
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |h i - 1|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h2
  have hvar : Sec8.var h = (d : ℝ)⁻¹ * ∑ i, (h i - 1) ^ 2 := by
    rw [Sec8.var, hm, slotAvg, div_eq_inv_mul]
  have hS : 0 ≤ ∑ i, |h i - 1| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  apply Real.le_sqrt_of_sq_le
  rw [hvar, mul_pow]
  calc ((d : ℝ)⁻¹) ^ 2 * (∑ i, |h i - 1|) ^ 2
      ≤ ((d : ℝ)⁻¹) ^ 2 * (d * ∑ i, (h i - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (d : ℝ)⁻¹ * ∑ i, (h i - 1) ^ 2 := by field_simp

end CriticalCounting.Walks.Prop31.Sec8.Holo

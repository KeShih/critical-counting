import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Combination

/-!
# Positive quadratures for the uniform law on `(0,1)` (helper for FT-5 `exists_quadrature`)

Design: `formalization/reports/APPROXHYP-design.md` §3 FT-5, §6.5.  Source:
`proof/interpolation.md:11` ("a fixed positive quadrature for uniform measure on `[0,1]`,
symmetric, with all nodes strictly interior, exact through degree `max(2,d−1)`").

This file proves the existence of a **positive** finite rule with nodes in `(0,1)` that is exact
for `x^k`, `k ≤ n` (`exists_pos_rule`); symmetrization is done in `AHHidden.lean`.  The proof is the
moment-cone argument:

* the moment vector `(1/2, …, 1/(n+1))` of the uniform law is the integral of the moment curve
  `x ↦ (x, …, x^n)` over `(0,1)` (`integral_curve`);
* the convex hull `C` of the curve on `(0,1)` has nonempty interior (its affine span is everything:
  a linear functional constant on the curve is zero, `linear_eq_zero`);
* if the moment vector were outside `C`, it would be outside `interior C`; Hahn–Banach gives `f`
  with `f < f(moment)` on `interior C`, hence `f(curve x) ≤ f(moment)` on `(0,1)`; the integral of
  the nonnegative continuous `f(moment) - f(curve x)` vanishes, so it vanishes on `(0,1)`, so `f` is
  constant on the curve, so `f = 0` — contradicting `f < f(moment)` at an interior point.

All statements here are proved helpers (not frozen).
-/

namespace CritFPTAS.AH.Moment

open MeasureTheory Set

/-- The moment curve `x ↦ (x^1, …, x^n)`. -/
def curve (n : ℕ) (x : ℝ) : Fin n → ℝ := fun i => x ^ (i.val + 1)

/-- The moments `(1/2, …, 1/(n+1))` of the uniform law on `(0,1)`. -/
noncomputable def unifMom (n : ℕ) : Fin n → ℝ := fun i => 1 / ((i.val : ℝ) + 2)

/-- A polynomial without constant term, constant on `(0,1)`, has zero coefficients. -/
theorem coeffs_eq_zero {n : ℕ} (a : Fin n → ℝ) (c : ℝ)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, ∑ i, a i * x ^ (i.val + 1) = c) : a = 0 := by
  classical
  set p : Polynomial ℝ :=
    ∑ i, Polynomial.C (a i) * Polynomial.X ^ (i.val + 1) - Polynomial.C c with hp
  have hroot : Ioo (0 : ℝ) 1 ⊆ {x | p.IsRoot x} := by
    intro x hx
    simp only [mem_ofPred_eq, Polynomial.IsRoot, hp, Polynomial.eval_sub,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, h x hx, sub_self]
  have hp0 : p = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot p ((Ioo_infinite (by norm_num : (0 : ℝ) < 1)).mono hroot)
  funext i
  have hc := congrArg (fun q : Polynomial ℝ => q.coeff (i.val + 1)) hp0
  simp only [hp, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    have : (i : ℕ) ≠ j := fun e => hj (Fin.ext e).symm
    simp [this]
  · simp

/-- A linear functional constant on the moment curve over `(0,1)` is zero. -/
theorem linear_eq_zero {n : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, f (curve n x) = c) : f = 0 := by
  classical
  set a : Fin n → ℝ := fun i => f (fun j => if i = j then 1 else 0) with ha_def
  have ha : a = 0 := coeffs_eq_zero a c fun x hx => by
    rw [← h x hx, LinearMap.pi_apply_eq_sum_univ f (curve n x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [curve, smul_eq_mul, ha_def]
    ring
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.pi_apply_eq_sum_univ f y, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := congrFun ha i
  simp only [ha_def, Pi.zero_apply] at this
  rw [this, smul_zero]

theorem continuous_curve (n : ℕ) : Continuous (curve n) :=
  continuous_pi fun _ => continuous_pow _

/-- The uniform probability law on `(0,1)`. -/
noncomputable abbrev unif : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif, Real.volume_Ioo]⟩

theorem integrable_curve_apply (n : ℕ) (i : Fin n) : Integrable (fun x => curve n x i) unif :=
  ((continuous_apply i).comp (continuous_curve n)).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem integrable_curve (n : ℕ) : Integrable (curve n) unif :=
  Integrable.of_eval (integrable_curve_apply n)

/-- **The moments of the uniform law are the integral of the moment curve.** -/
theorem integral_curve (n : ℕ) : ∫ x, curve n x ∂unif = unifMom n := by
  funext i
  rw [eval_integral (integrable_curve_apply n) i]
  simp only [curve, unifMom, unif]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  push_cast
  ring

/-- **The uniform moment vector lies in the convex hull of the moment curve on `(0,1)`.** -/
theorem unifMom_mem_convexHull (n : ℕ) : unifMom n ∈ convexHull ℝ (curve n '' Ioo 0 1) := by
  set C := convexHull ℝ (curve n '' Ioo 0 1) with hCdef
  have hC : Convex ℝ C := convex_convexHull ℝ _
  have hx0 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  -- the interior of `C` is nonempty
  have hint : (interior C).Nonempty := by
    rw [hCdef, interior_convexHull_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
        ⟨curve n (1 / 2), mem_image_of_mem _ hx0⟩]
    by_contra hne
    obtain ⟨f, hf0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine hf0 (linear_eq_zero f (f (curve n (1 / 2))) fun x hx => ?_)
    have hmem := hker (vsub_mem_vectorSpan ℝ (mem_image_of_mem (curve n) hx)
      (mem_image_of_mem (curve n) hx0))
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at hmem
    exact hmem
  by_contra hnot
  have hnot' : unifMom n ∉ interior C := fun h => hnot (interior_subset h)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior hnot'
  -- `f` is at most `f(moment)` on the curve
  have hle : ∀ x ∈ Ioo (0 : ℝ) 1, f (curve n x) ≤ f (unifMom n) := by
    intro x hx
    have h1 : curve n x ∈ closure (interior C) := by
      rw [hC.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hx))
    exact closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const) h1
  set q : ℝ → ℝ := fun x => f (unifMom n) - f (curve n x) with hq_def
  have hqc : Continuous q := continuous_const.sub (f.continuous.comp (continuous_curve n))
  have hq0 : ∫ x, q x ∂unif = 0 := by
    simp only [hq_def]
    rw [integral_sub (integrable_const _) (f.integrable_comp (integrable_curve n)),
      f.integral_comp_comm (integrable_curve n), integral_curve]
    simp
  have hqeq : ∀ x ∈ Ioo (0 : ℝ) 1, q x = 0 := by
    intro x₀ hx₀
    by_contra hq₀
    have hopen : IsOpen (Function.support q ∩ Ioo 0 1) :=
      (show IsOpen {x | q x ≠ 0} from isOpen_ne_fun hqc continuous_const).inter isOpen_Ioo
    have hvol : 0 < volume (Function.support q ∩ Ioo 0 1) :=
      hopen.measure_pos volume ⟨x₀, hq₀, hx₀⟩
    have hpos := (setIntegral_pos_iff_support_of_nonneg_ae (μ := volume) (s := Ioo (0 : ℝ) 1)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun x hx =>
        sub_nonneg.2 (hle x hx)))
      (hqc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).2 hvol
    rw [hq0] at hpos
    exact lt_irrefl 0 hpos
  have hfz := linear_eq_zero f.toLinearMap (f (unifMom n)) fun x hx => by
    have := hqeq x hx
    simp only [hq_def] at this
    simp only [ContinuousLinearMap.coe_coe]
    linarith
  obtain ⟨a, ha⟩ := hint
  have hlt := hf a ha
  have h0 : ∀ y, f y = 0 := fun y => by
    have := LinearMap.congr_fun hfz y
    simpa using this
  rw [h0, h0] at hlt
  exact lt_irrefl 0 hlt

/-- **A positive finite rule exact through degree `n`**: positive weights summing to `1` at nodes
in `(0,1)`, integrating `x^{k+1}` exactly for `k < n`. -/
theorem exists_pos_rule (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (w r : ι → ℝ), (∀ i, 0 < w i) ∧ (∀ i, 0 < r i ∧ r i < 1) ∧
      ∑ i, w i = 1 ∧ ∀ k : ℕ, k < n → ∑ i, w i * r i ^ (k + 1) = 1 / ((k : ℝ) + 2) := by
  classical
  obtain ⟨ι, hι, w, z, hw0, hw1, hz, hsum⟩ :=
    mem_convexHull_iff_exists_fintype.1 (unifMom_mem_convexHull n)
  choose r hr hrz using fun i => (mem_image _ _ _).1 (hz i)
  refine ⟨{i // 0 < w i}, inferInstance, fun i => w i, fun i => r i, fun i => i.2,
    fun i => hr i, ?_, fun k hk => ?_⟩
  · have h1 : ∑ i : {i // 0 < w i}, w i = ∑ i ∈ Finset.univ.filter (fun i => 0 < w i), w i :=
      (Finset.sum_subtype _ (by simp) w).symm
    rw [h1, Finset.sum_filter_of_ne (fun i _ hi => lt_of_le_of_ne (hw0 i) (Ne.symm hi)), hw1]
  · have hk' := congrFun hsum ⟨k, hk⟩
    rw [Finset.sum_apply] at hk'
    simp only [Pi.smul_apply, smul_eq_mul, unifMom] at hk'
    have h1 : ∑ i : {i // 0 < w i}, w i * r i ^ (k + 1) =
        ∑ i ∈ Finset.univ.filter (fun i => 0 < w i), w i * r i ^ (k + 1) :=
      (Finset.sum_subtype _ (by simp) (fun i => w i * r i ^ (k + 1))).symm
    rw [h1, Finset.sum_filter_of_ne (fun i _ hi => lt_of_le_of_ne (hw0 i)
      (Ne.symm (left_ne_zero_of_mul hi)))]
    rw [← hk']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hrz i]
    rfl

end CritFPTAS.AH.Moment

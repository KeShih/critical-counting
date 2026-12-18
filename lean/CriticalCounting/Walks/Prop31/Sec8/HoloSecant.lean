import CriticalCounting.Walks.Prop31.Sec8.HoloSlope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Sec8/HoloSecant: the complex chord slopes `b_i` (B3 S8.3(g))

Lane L8 (analytic inputs of §8). Paper (§8, tex 621–623):

> Put `a_i(y) = -d ∂_i F(y)` and `b_i = ∫_0^1 a_i((1-t)y + ty') dt`.

B3 S8.3(g): "`b_i` extends holomorphically and boundedly to a fixed complex tube `𝒰_2` about
`Box²` … segments of the convex tube stay in the tube."

* `bC d y y' i = ∫_0^1 slopeC d (y + t (y' - y)) i dt` (complex);
* `bC_ofReal`: `bC d x x' i = b_i(x, x')` (`AngularLoss.RealPair.secant`) for all real `x, x'`;
* `hasFDerivAt_bC`, `differentiableOn_bC`: `(y, y') ↦ b_i(y, y')` is complex differentiable on
  `OS d ×ˢ OS d` (differentiation under the integral sign, `hasFDerivAt_integral_of_dominated_of_
  fderiv_le`, with the bound `3 K1 d` from `HoloSlope`); analyticity then follows from
  `HoloAnalytic` after composing with linear coordinate maps.

## Deviations

None.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting CriticalCounting.Walks.Prop31.FC MeasureTheory
open scoped Interval

variable {d : ℕ}

/-- Pairs of complex tuples. -/
abbrev PP (d : ℕ) := (Fin d → ℂ) × (Fin d → ℂ)

/-- The segment point `y + t (y' - y)`. -/
def segC (p : PP d) (t : ℝ) : Fin d → ℂ := p.1 + (t : ℂ) • (p.2 - p.1)

/-- The complex chord slope `b_i(y, y') = ∫_0^1 A_i(y + t(y' - y)) dt`. -/
def bC (d : ℕ) (y y' : Fin d → ℂ) (i : Fin d) : ℂ :=
  ∫ t in (0 : ℝ)..1, slopeC d (y + (t : ℂ) • (y' - y)) i

/-- The linear part of the segment. -/
def Lseg (d : ℕ) (t : ℝ) : PP d →L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearMap.fst ℂ _ _ +
    (t : ℂ) • (ContinuousLinearMap.snd ℂ _ _ - ContinuousLinearMap.fst ℂ _ _)

lemma Lseg_apply (t : ℝ) (p : PP d) : Lseg d t p = segC p t := by
  simp [Lseg, segC]

lemma norm_Lseg_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖Lseg d t‖ ≤ 3 := by
  have hf : ‖ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.norm_fst_le _ _ _
  have hs : ‖ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin d → ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.norm_snd_le _ _ _
  have ht' : ‖(t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
  unfold Lseg
  calc _ ≤ ‖ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ)‖ +
        ‖(t : ℂ) • (ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin d → ℂ) -
          ContinuousLinearMap.fst ℂ _ _)‖ := norm_add_le _ _
    _ ≤ 1 + 1 * (1 + 1) := by
        refine add_le_add hf ?_
        rw [norm_smul]
        exact mul_le_mul ht' ((norm_sub_le _ _).trans (add_le_add hs hf)) (norm_nonneg _)
          zero_le_one
    _ = 3 := by norm_num

lemma continuous_Lseg (d : ℕ) : Continuous (Lseg d) := by
  unfold Lseg
  exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

lemma continuous_segC (p : PP d) : Continuous (segC p) := by
  unfold segC
  exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

lemma segC_mem {p : PP d} (hp : p ∈ OS d ×ˢ OS d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    segC p t ∈ OS d :=
  oTube_convex_comb hp.1 hp.2 ht

lemma uIoc_sub_Icc {t : ℝ} (ht : t ∈ Ι (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := by
  rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩

/-- **Differentiation under the integral sign** for the chord slopes. -/
theorem hasFDerivAt_bC {p0 : PP d} (hp0 : p0 ∈ OS d ×ˢ OS d) (i : Fin d) :
    HasFDerivAt (fun p : PP d => bC d p.1 p.2 i)
      (∫ t in (0 : ℝ)..1, (fderiv ℂ (fun w => slopeC d w i) (segC p0 t)).comp (Lseg d t)) p0 := by
  set f : (Fin d → ℂ) → ℂ := fun w => slopeC d w i with hfdef
  have hfa : AnalyticOnNhd ℂ f (DomS d) := analyticOnNhd_slopeC d i
  have hfc : ContinuousOn f (DomS d) := hfa.continuousOn
  have hf'c : ContinuousOn (fderiv ℂ f) (DomS d) := hfa.fderiv.continuousOn
  have hs : OS d ×ˢ OS d ∈ nhds p0 := ((isOpen_OS d).prod (isOpen_OS d)).mem_nhds hp0
  have hcont : ∀ p ∈ OS d ×ˢ OS d, ContinuousOn (fun t => f (segC p t)) (Icc 0 1) :=
    fun p hp => hfc.comp (continuous_segC p).continuousOn fun t ht =>
      OS_sub_DomS d (segC_mem hp ht)
  have hcont' : ContinuousOn (fun t => (fderiv ℂ f (segC p0 t)).comp (Lseg d t)) (Icc 0 1) :=
    (hf'c.comp (continuous_segC p0).continuousOn fun t ht =>
      OS_sub_DomS d (segC_mem hp0 ht)).clm_comp (continuous_Lseg d).continuousOn
  have hsub : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := fun t ht => uIoc_sub_Icc ht
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun p t => f (segC p t)) (F' := fun p t => (fderiv ℂ f (segC p t)).comp (Lseg d t))
    (bound := fun _ => K1 d * 3) hs
    (Filter.eventually_of_mem hs fun p hp =>
      ((hcont p hp).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ((hcont p0 hp0).intervalIntegrable_of_Icc zero_le_one)
    ((hcont'.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht p hp => by
      have ht' := uIoc_sub_Icc ht
      have hA := norm_fderiv_slopeC_le (i := i)
        (oTube_subset_polyRect _ _ _ (segC_mem hp ht'))
      calc ‖(fderiv ℂ f (segC p t)).comp (Lseg d t)‖
          ≤ ‖fderiv ℂ f (segC p t)‖ * ‖Lseg d t‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ K1 d * 3 := mul_le_mul hA (norm_Lseg_le ht') (norm_nonneg _)
            ((norm_nonneg _).trans hA))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht p hp => by
      have ht' := uIoc_sub_Icc ht
      have hfd : HasFDerivAt f (fderiv ℂ f (segC p t)) (segC p t) :=
        (hfa _ (OS_sub_DomS d (segC_mem hp ht'))).differentiableAt.hasFDerivAt
      have hL : HasFDerivAt (fun p : PP d => segC p t) (Lseg d t) p := by
        have h := (Lseg d t).hasFDerivAt (x := p)
        have e : (fun p : PP d => segC p t) = Lseg d t := by
          funext q; exact (Lseg_apply t q).symm
        rw [e]; exact h
      exact HasFDerivAt.comp (g := f) (f := fun p : PP d => segC p t) p hfd hL)
  exact key

theorem differentiableOn_bC (d : ℕ) (i : Fin d) :
    DifferentiableOn ℂ (fun p : PP d => bC d p.1 p.2 i) (OS d ×ˢ OS d) := fun _ hp =>
  (hasFDerivAt_bC hp i).differentiableAt.differentiableWithinAt

/-- **Real agreement of the chord slopes**: `bC d x x' i = b_i(x, x')`. -/
theorem bC_ofReal (y y' : Fin d → ℝ) (i : Fin d) :
    bC d (ofRealV y) (ofRealV y') i = (AngularLoss.RealPair.secant y y' i : ℂ) := by
  unfold bC AngularLoss.RealPair.secant AngularLoss.Chord.av
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e : ofRealV y + (t : ℂ) • (ofRealV y' - ofRealV y) =
      ofRealV (AngularLoss.RealPair.move y y' t) := by
    funext l
    simp [ofRealV, AngularLoss.RealPair.move_apply, AngularLoss.RealPair.diff]
  rw [e, slopeC_ofReal]

end CriticalCounting.Walks.Prop31.Sec8.Holo

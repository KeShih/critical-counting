import CriticalCounting.Walks.Prop31.FC.CauchyEst
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Sec8/HoloTube: fixed tubes about real boxes, by compactness

Lane L8 (analytic inputs of §8). Blueprint B3 S8.14(g) (proof):

> rad is a polynomial in `(y,y',w)` through `b`; real values `≥ r_0` by (a); uniform continuity
> of a holomorphic function on a compact set gives a fixed tube with `Re rad ≥ r_0/2` …

Paper (§8, tex 650): "uniformly positive by compactness". The tube of the analytic observation is
L7's closed polyrectangle `polyRect lo hi r = ∏_l [lo_l − r, hi_l + r] × [−r, r]`; its `r = 0`
member is the real box.

* `isCompact_polyRect`;
* `exists_polyRect_subset`: if an open `V` contains the real box `polyRect lo hi 0`, then
  `polyRect lo hi r ⊆ V` for some `r > 0` (compactness: `IsCompact.exists_thickening_subset_open`);
* `oTube lo hi r`: the open polyrectangle; it is open, convex in the segment form, and
  `polyRect lo hi r' ⊆ oTube lo hi r ⊆ polyRect lo hi r` for `r' < r`;
* `ofRealV`, `ofRealV_mem`: real points of the box.

## Deviations

The tube width is obtained by compactness (an existential `r > 0` depending only on the fixed
functions), not by explicit estimates, exactly as in the blueprint.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set Metric CriticalCounting.Walks.Prop31.FC

variable {N : ℕ}

lemma polyRect_eq_pi (lo hi : Fin N → ℝ) (r : ℝ) :
    polyRect lo hi r = univ.pi fun l => Icc (lo l - r) (hi l + r) ×ℂ Icc (-r) r := by
  ext ζ; simp [polyRect, mem_reProdIm]

lemma isCompact_polyRect (lo hi : Fin N → ℝ) (r : ℝ) : IsCompact (polyRect lo hi r) := by
  rw [polyRect_eq_pi]
  exact isCompact_univ_pi fun l => isCompact_Icc.reProdIm isCompact_Icc

/-- Real points `x ↦ (x_l : ℂ)`. -/
def ofRealV (x : Fin N → ℝ) : Fin N → ℂ := fun l => (x l : ℂ)

lemma ofRealV_mem {lo hi x : Fin N → ℝ} (hx : ∀ l, x l ∈ Icc (lo l) (hi l)) {r : ℝ}
    (hr : 0 ≤ r) : ofRealV x ∈ polyRect lo hi r := fun l => by
  simp only [ofRealV, ofReal_re, ofReal_im]
  exact ⟨⟨by linarith [(hx l).1], by linarith [(hx l).2]⟩, ⟨by linarith, hr⟩⟩

/-- **Fixed tubes by compactness.** -/
theorem exists_polyRect_subset {lo hi : Fin N → ℝ} (hlh : ∀ l, lo l ≤ hi l)
    {V : Set (Fin N → ℂ)} (hV : IsOpen V) (h0 : polyRect lo hi 0 ⊆ V) :
    ∃ r > 0, polyRect lo hi r ⊆ V := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_polyRect lo hi 0).exists_thickening_subset_open hV h0
  refine ⟨δ / 4, by positivity, fun ζ hζ => hsub ?_⟩
  rw [mem_thickening_iff]
  set x : Fin N → ℂ := fun l => ((max (lo l) (min (ζ l).re (hi l)) : ℝ) : ℂ)
  refine ⟨x, fun l => ?_, ?_⟩
  · simp only [x, ofReal_re, ofReal_im, sub_zero, add_zero, neg_zero]
    exact ⟨⟨le_max_left _ _, max_le (hlh l) (min_le_right _ _)⟩, ⟨le_rfl, le_rfl⟩⟩
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_)
      (by linarith : δ / 2 < δ)
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hζ l
    have hre : |(ζ l - x l).re| ≤ δ / 4 := by
      simp only [x, sub_re, ofReal_re]
      rw [abs_le]
      constructor
      · have : max (lo l) (min (ζ l).re (hi l)) ≤ max (lo l) (ζ l).re :=
          max_le_max le_rfl (min_le_left _ _)
        rcases le_total (lo l) (ζ l).re with h | h
        · rw [max_eq_right h] at this; linarith
        · rw [max_eq_left h] at this; linarith
      · rcases le_total (ζ l).re (hi l) with h | h
        · rw [min_eq_left h]
          have := le_max_right (lo l) (ζ l).re; linarith
        · rw [min_eq_right h, max_eq_right (hlh l)]; linarith
    have him : |(ζ l - x l).im| ≤ δ / 4 := by
      simp only [x, sub_im, ofReal_im, sub_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Pi.sub_apply]
    linarith [Complex.norm_le_abs_re_add_abs_im (ζ l - x l)]

/-! ### Open tubes -/

/-- The open polyrectangle `∏_l (lo_l − r, hi_l + r) × (−r, r)`. -/
def oTube (lo hi : Fin N → ℝ) (r : ℝ) : Set (Fin N → ℂ) :=
  {ζ | ∀ l, lo l - r < (ζ l).re ∧ (ζ l).re < hi l + r ∧ -r < (ζ l).im ∧ (ζ l).im < r}

lemma isOpen_oTube (lo hi : Fin N → ℝ) (r : ℝ) : IsOpen (oTube lo hi r) := by
  have : oTube lo hi r = ⋂ l, ({ζ : Fin N → ℂ | lo l - r < (ζ l).re} ∩
      {ζ | (ζ l).re < hi l + r} ∩ {ζ | -r < (ζ l).im} ∩ {ζ | (ζ l).im < r}) := by
    ext ζ; simp [oTube, and_assoc]
  rw [this]
  refine isOpen_iInter_of_finite fun l => ?_
  have hre : Continuous fun ζ : Fin N → ℂ => (ζ l).re := continuous_re.comp (continuous_apply l)
  have him : Continuous fun ζ : Fin N → ℂ => (ζ l).im := continuous_im.comp (continuous_apply l)
  exact (((isOpen_lt continuous_const hre).inter (isOpen_lt hre continuous_const)).inter
    (isOpen_lt continuous_const him)).inter (isOpen_lt him continuous_const)

lemma oTube_subset_polyRect (lo hi : Fin N → ℝ) (r : ℝ) : oTube lo hi r ⊆ polyRect lo hi r :=
  fun ζ hζ l => by
    obtain ⟨a1, a2, a3, a4⟩ := hζ l
    exact ⟨⟨a1.le, a2.le⟩, ⟨a3.le, a4.le⟩⟩

lemma polyRect_subset_oTube (lo hi : Fin N → ℝ) {r r' : ℝ} (h : r' < r) :
    polyRect lo hi r' ⊆ oTube lo hi r := fun ζ hζ l => by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hζ l
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma oTube_convex_comb {lo hi : Fin N → ℝ} {r : ℝ} {x y : Fin N → ℂ}
    (hx : x ∈ oTube lo hi r) (hy : y ∈ oTube lo hi r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + (t : ℂ) • (y - x) ∈ oTube lo hi r := by
  intro l
  obtain ⟨a1, a2, a3, a4⟩ := hx l
  obtain ⟨b1, b2, b3, b4⟩ := hy l
  obtain ⟨t0, t1⟩ := ht
  have hre : (x l + (t : ℂ) • (y l - x l)).re = (1 - t) * (x l).re + t * (y l).re := by
    simp [smul_eq_mul]; ring
  have him : (x l + (t : ℂ) • (y l - x l)).im = (1 - t) * (x l).im + t * (y l).im := by
    simp [smul_eq_mul]; ring
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
  rw [hre, him]
  rcases eq_or_lt_of_le t0 with h0 | h0
  · subst h0; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact ⟨a1, a2, a3, a4⟩
  · refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma polyRect_zero_subset_oTube (lo hi : Fin N → ℝ) {r : ℝ} (hr : 0 < r) :
    polyRect lo hi 0 ⊆ oTube lo hi r := polyRect_subset_oTube lo hi hr

/-- A function continuous on the polyrectangle is bounded there. -/
lemma exists_bound_polyRect (lo hi : Fin N → ℝ) (r : ℝ) {f : (Fin N → ℂ) → ℂ}
    (hf : ContinuousOn f (polyRect lo hi r)) : ∃ M, ∀ ζ ∈ polyRect lo hi r, ‖f ζ‖ ≤ M :=
  (isCompact_polyRect lo hi r).exists_bound_of_continuousOn hf

end CriticalCounting.Walks.Prop31.Sec8.Holo

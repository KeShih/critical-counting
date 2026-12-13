import CriticalCounting.HardCore.Forecast.CalibratedLoss
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Appendix D.3: actual real Ψ-chords, common deletion, signed transport

The pointwise input to the gap theorem is exactly (U3), not a hypothesis
about chords. Warm persistence uses (U4) directly and does not need (U3).
There is no choice of mean-value point in the definition of a slope.
No assertion here about complex tubes or lifting across a forced departure.

Integration notes (review). Scope (review 2026-12-13). Let psi be any real order isomorphism with psi' = exp(h(· − y*)), h(z) = (δ/b) log cosh(bz); `chart_exists` builds one with psi(0) = 0, the paper's Ψ. For two child tuples in [0,2]^d (absent or deleted children have angle 0) and a common parent gate, `calibrated_chord` proves the real (U5) of Appendix D.3 (paper line 1260) for U = `row live` with R = H_x^2 + H_y^2 + 1_{common deletion}: E U^2 <= 1 − R/(48 G), (U_i − 1)^2 <= 9 d^3 R, and 0 <= 1 − E U <= (2d(5d+4) + dδb/2) R. Here U_i is the integral of the calibrated slope a#_i along the straight chord in psi-coordinates when the parent is live, and 0 at a common deletion. It also proves the exact transport identity psi(F_gate(y)) − psi(F_gate(x)) = −E_i U_i (psi(y_i) − psi(x_i)). `warm_chord` proves E_i U_i^p <= 1 for live chords between two warm tuples (paper line 1262), for every order isomorphism psi. Nonnegativity of U and the deleted-row and |U|^p forms needed for the Hölder step at line 1314 are immediate but not stated. `different_gate_impossible` only shows that the identity cannot hold across different parent gates with identical children. It motivates the stop σ and is not a general obstruction. Not proved here: complex, tube or lifted chord slopes and their contour bounds ((U7), line 1293ff), the tree-level drift up to σ, (U6) and (U8)–(U9) (a conditional (U8) for the unlifted real-diagonal step is in `DiagonalLoss.lean`; (U6) from (A1) is in `RawRowTrial.lean`), and the joint parameter choice with (U4).

Contributed through the Dot helper handoff resumed-forecast-20261213/U5-U6; rechecked here.
-/

noncomputable section

namespace CriticalCounting.AngularLoss.Chord

open Real Finset MeasureTheory Warm

variable {d : ℕ} {δ b : ℝ}

abbrev Box {k : ℕ} (x : Fin k → ℝ) := ∀ i, x i ∈ Set.Icc (0 : ℝ) 2

/-- Integrate over the full unit interval, of mass one. -/
def av (f : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, f t

lemma av_const (r : ℝ) : av (fun _ => r) = r := by
  simp [av, intervalIntegral.integral_const]

lemma av_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ g t) : av f ≤ av g :=
  intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) h

lemma av_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    av (fun t => f t + g t) = av f + av g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma av_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    av (fun t => f t - g t) = av f - av g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma av_mul (r : ℝ) (f : ℝ → ℝ) : av (fun t => r * f t) = r * av f :=
  intervalIntegral.integral_const_mul r f

lemma av_div (f : ℝ → ℝ) (r : ℝ) : av (fun t => f t / r) = av f / r :=
  intervalIntegral.integral_div r f

lemma av_slot (z : ℝ → Fin d → ℝ) (hz : ∀ i, Continuous (fun t => z t i)) :
    av (fun t => slotAvg (z t)) = slotAvg (fun i => av (fun t => z t i)) := by
  unfold slotAvg av
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (f := fun i t => z t i)
      (fun i _ => (hz i).intervalIntegrable _ _)]

lemma slot_cont (z : ℝ → Fin d → ℝ) (hz : ∀ i, Continuous (fun t => z t i)) :
    Continuous (fun t => slotAvg (z t)) :=
  (continuous_finsetSum univ fun i _ => hz i).div_const _

lemma av_convex {s : Set ℝ} {f : ℝ → ℝ} {p : ℕ} (hf : Continuous f)
    (hs : IsClosed s) (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ s)
    (hg : ConvexOn ℝ s (fun x : ℝ => x ^ p)) :
    av f ^ p ≤ av (fun t => f t ^ p) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hfm : ∀ᵐ t ∂μ, f t ∈ s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hm t ⟨ht.1.le, ht.2⟩
  unfold av
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact hg.map_integral_le (continuous_id.pow p).continuousOn hs hfm
    (hf.intervalIntegrable 0 1).1 ((hf.pow p).intervalIntegrable 0 1).1

lemma av_square {f : ℝ → ℝ} (hf : Continuous f) :
    av f ^ 2 ≤ av (fun t => f t ^ 2) :=
  av_convex hf isClosed_univ (fun _ _ => Set.mem_univ _) (even_two.convexOn_pow)

lemma av_segment (x y : ℝ) :
    (x ^ 2 + y ^ 2) / 6 ≤ av (fun t => (x + t * (y - x)) ^ 2) := by
  have he : (fun t : ℝ => (x + t * (y - x)) ^ 2) =
      (fun t : ℝ => x ^ 2 + (2 * x * (y - x) * t + (y - x) ^ 2 * t ^ 2)) := by
    funext t
    ring
  have h₁ : Continuous (fun t : ℝ => 2 * x * (y - x) * t) :=
    continuous_const.mul continuous_id
  have h₂ : Continuous (fun t : ℝ => (y - x) ^ 2 * t ^ 2) :=
    continuous_const.mul (continuous_id.pow 2)
  have hi : av (fun t => t) = 1 / 2 := by unfold av; rw [integral_id]; norm_num
  have hq : av (fun t => t ^ 2) = 1 / 3 := by unfold av; rw [integral_pow]; norm_num
  have hsum : Continuous (fun t : ℝ => 2 * x * (y - x) * t + (y - x) ^ 2 * t ^ 2) :=
    h₁.add h₂
  rw [he, av_add continuous_const hsum, av_const, av_add h₁ h₂,
    av_mul (2 * x * (y - x)) (fun t => t), av_mul ((y - x) ^ 2) (fun t => t ^ 2), hi, hq]
  linarith only [sq_nonneg (x + y)]

/-- A real coordinate and its physical derivative. -/
def Chart (ψ : ℝ ≃o ℝ) (δ b c : ℝ) : Prop :=
  ∀ x, HasDerivAt (fun z => ψ z) (exp (height δ b c x)) x

lemma height_cont (hb : 0 < b) (δ c : ℝ) : Continuous (height δ b c) :=
  continuous_iff_continuousAt.mpr fun t => (height_deriv hb δ c t).continuousAt

lemma stretch {c : ℝ} (hδ : 0 < δ) (hb : 0 < b) (x : ℝ) :
    1 ≤ exp (height δ b c x) :=
  Real.one_le_exp_iff.mpr (mul_nonneg (div_pos hδ hb).le (Real.log_nonneg (one_le_cosh _)))

lemma separation {c : ℝ} {f : ℝ → ℝ} (hδ : 0 < δ) (hb : 0 < b)
    (hf : ∀ x, HasDerivAt f (exp (height δ b c x)) x) {x y : ℝ} (hxy : x ≤ y) :
    y - x ≤ f y - f x := by
  rcases hxy.eq_or_lt with h | h
  · subst y; simp
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope f (fun z => exp (height δ b c z)) h
    (fun z _ => (hf z).continuousAt.continuousWithinAt) (fun z _ => hf z)
  have h₁ := (stretch (c := c) hδ hb t).trans_eq ht
  simpa using (le_div_iff₀ (sub_pos.mpr h)).mp h₁

/-- The actual primitive is an order isomorphism of ℝ. Thus the chord
does not need a local selector, even when a child slot is zero. -/
theorem chart_exists (hδ : 0 < δ) (hb : 0 < b) (c : ℝ) :
    ∃ ψ : ℝ ≃o ℝ, ψ 0 = 0 ∧ Chart ψ δ b c := by
  let f := fun x : ℝ => ∫ t in (0 : ℝ)..x, exp (height δ b c t)
  have he : Continuous (fun t => exp (height δ b c t)) := (height_cont hb δ c).rexp
  have hf : ∀ x, HasDerivAt f (exp (height δ b c x)) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable _ _)
      he.aestronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt
  have hz : f 0 = 0 := by simp [f]
  have hmono : StrictMono f := fun x y h => sub_pos.mp
    ((sub_pos.mpr h).trans_le (separation hδ hb hf h.le))
  have hsur : Function.Surjective f := by
    intro y
    have h₁ := separation hδ hb hf (show -|y| ≤ 0 by simp)
    have h₂ := separation hδ hb hf (abs_nonneg y)
    have hy : y ∈ Set.Icc (f (-|y|)) (f |y|) :=
      ⟨by linarith only [h₁, hz, neg_abs_le y], by linarith only [h₂, hz, le_abs_self y]⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -|y| ≤ |y| by linarith only [abs_nonneg y])
      (show ContinuousOn f (Set.Icc (-|y|) |y|) from
        fun z _ => (hf z).continuousAt.continuousWithinAt) hy
    exact ⟨x, hx⟩
  exact ⟨StrictMono.orderIsoOfSurjective f hmono hsur, hz, hf⟩

/-- The (callee-supplied) upper height bound is only needed on the real box. -/
lemma chart_sq {ψ : ℝ ≃o ℝ} {c : ℝ} (hδ : 0 < δ) (hb : 0 < b)
    (hψ : Chart ψ δ b c) (hh : ∀ x ∈ Set.Icc (0 : ℝ) 2, height δ b c x ≤ 1 / 2)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    (x - y) ^ 2 ≤ (ψ x - ψ y) ^ 2 ∧ (ψ x - ψ y) ^ 2 ≤ 4 * (x - y) ^ 2 := by
  have hl : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 2 → v ∈ Set.Icc (0 : ℝ) 2 → u ≤ v →
      (v - u) ^ 2 ≤ (ψ v - ψ u) ^ 2 ∧ (ψ v - ψ u) ^ 2 ≤ 4 * (v - u) ^ 2 := by
    intro u v hu hv huv
    have hg := separation hδ hb hψ huv
    have hn := sub_nonneg.mpr huv
    have hpos := hn.trans hg
    refine ⟨pow_le_pow_left₀ hn hg 2, ?_⟩
    rcases huv.eq_or_lt with h | h
    · subst v; simp
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun z => ψ z)
      (fun z => exp (height δ b c z)) h (fun z _ => (hψ z).continuousAt.continuousWithinAt)
      (fun z _ => hψ z)
    have hh' := hh t ⟨hu.1.trans ht.1.le, ht.2.le.trans hv.2⟩
    have he' : exp (height δ b c t) ≤ 2 := by
      have he₁ := Real.add_one_le_exp (-height δ b c t)
      rw [Real.exp_neg] at he₁
      have he₂ : (1 : ℝ) / 2 ≤ (exp (height δ b c t))⁻¹ := by linarith only [he₁, hh']
      rw [← one_div, div_le_div_iff₀ (by norm_num) (exp_pos _)] at he₂
      linarith only [he₂]
    rw [he, div_le_iff₀ (sub_pos.mpr h)] at he'
    have hu' := pow_le_pow_left₀ hpos he' 2
    linarith only [hu']
  rcases le_total y x with h | h
  · exact hl y x hy hx h
  · rw [sub_sq_comm x y, sub_sq_comm (ψ x) (ψ y)]
    exact hl x y hx hy h

/-- Follows a straight line in the transformed coordinates. -/
def arc (ψ : ℝ ≃o ℝ) (x y : Fin d → ℝ) (t : ℝ) (i : Fin d) : ℝ :=
  ψ.symm (ψ (x i) + t * (ψ (y i) - ψ (x i)))

lemma arc_cont (ψ : ℝ ≃o ℝ) (x y : Fin d → ℝ) (i : Fin d) :
    Continuous (fun t => arc ψ x y t i) :=
  ψ.symm.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))

lemma arc_mem {ψ : ℝ ≃o ℝ} {x y : Fin d → ℝ} {a z : ℝ} {i : Fin d}
    (hx : x i ∈ Set.Icc a z) (hy : y i ∈ Set.Icc a z)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    arc ψ x y t i ∈ Set.Icc a z := by
  have h₀ := ψ.monotone hx.1
  have h₁ := ψ.monotone hy.1
  have h₂ := ψ.monotone hx.2
  have h₃ := ψ.monotone hy.2
  have hh := sub_nonneg.mpr ht.2
  have h : ψ a ≤ ψ (x i) + t * (ψ (y i) - ψ (x i)) := by
    linarith only [mul_le_mul_of_nonneg_left h₀ hh, mul_le_mul_of_nonneg_left h₁ ht.1]
  have h' : ψ (x i) + t * (ψ (y i) - ψ (x i)) ≤ ψ z := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hh, mul_le_mul_of_nonneg_left h₃ ht.1]
  unfold arc
  exact ⟨by simpa using ψ.symm.monotone h, by simpa using ψ.symm.monotone h'⟩

lemma arc_energy_upper (ψ : ℝ ≃o ℝ) (x y : Fin d → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    energy (arc ψ x y t) ≤ energy x + energy y := by
  unfold energy
  rw [← slotAvg_add]
  apply slotAvg_mono
  intro i
  let a := max |x i - yStar d| |y i - yStar d|
  have hm : ∀ z : ℝ, |z - yStar d| ≤ a ↔ z ∈ Set.Icc (yStar d - a) (yStar d + a) := by
    intro z
    rw [abs_le, Set.mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith only [h, h']
  have hs := (hm _).mpr (arc_mem (ψ := ψ) (x := x) (y := y) (i := i)
    ((hm _).mp (le_max_left _ _)) ((hm _).mp (le_max_right _ _)) ht)
  rcases le_total |x i - yStar d| |y i - yStar d| with h | h
  · unfold a at hs
    rw [max_eq_right h] at hs
    exact (sq_le_sq.mpr hs).trans (le_add_of_nonneg_left (sq_nonneg _))
  · unfold a at hs
    rw [max_eq_left h] at hs
    exact (sq_le_sq.mpr hs).trans (le_add_of_nonneg_right (sq_nonneg _))

lemma cont_energy (ψ : ℝ ≃o ℝ) (x y : Fin d → ℝ) :
    Continuous (fun t => energy (arc ψ x y t)) :=
  slot_cont (fun t i => (arc ψ x y t i - yStar d) ^ 2)
    (fun i => ((arc_cont ψ x y i).sub continuous_const).pow 2)

/-- Integrated squared distance is at least 1/24 of the endpoint sum,
including opposite-side endpoints and chords with zero displacement. -/
lemma arc_energy_lower {ψ : ℝ ≃o ℝ} (hd : 2 ≤ d)
    (hδ : 0 < δ) (hb : 0 < b) (hψ : Chart ψ δ b (yStar d))
    (hh : ∀ z ∈ Set.Icc (0 : ℝ) 2, height δ b (yStar d) z ≤ 1 / 2)
    {x y : Fin d → ℝ} (hx : Box x) (hy : Box y) :
    (energy x + energy y) / 24 ≤ av (fun t => energy (arc ψ x y t)) := by
  let v := fun t i => (arc ψ x y t i - yStar d) ^ 2
  have hv : ∀ i, Continuous (fun t => v t i) :=
    fun i => ((arc_cont ψ x y i).sub continuous_const).pow 2
  change (energy x + energy y) / 24 ≤ av (fun t => slotAvg (v t))
  rw [av_slot v hv]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mpr
  unfold energy
  rw [← slotAvg_add, mul_comm _ (24 : ℝ), ← slotAvg_mul]
  apply slotAvg_mono
  intro i
  have hx' := (chart_sq hδ hb hψ hh (hx i) (yStar_mem hd)).1
  have hy' := (chart_sq hδ hb hψ hh (hy i) (yStar_mem hd)).1
  let X := ψ (x i) - ψ (yStar d)
  let Y := ψ (y i) - ψ (yStar d)
  have hseg := av_segment X Y
  have h₁ : Continuous (fun t => (X + t * (Y - X)) ^ 2) :=
    (continuous_const.add (continuous_id.mul continuous_const)).pow 2
  have h₂ : Continuous (fun t => 4 * v t i) := continuous_const.mul (hv i)
  have hg := av_mono h₁ h₂ (by
    intro t ht
    have h₃ := (chart_sq hδ hb hψ hh
      (arc_mem (ψ := ψ) (x := x) (y := y) (hx i) (hy i) ht) (yStar_mem hd)).2
    have hu : X + t * (Y - X) = ψ (arc ψ x y t i) - ψ (yStar d) := by
      unfold X Y arc
      rw [OrderIso.apply_symm_apply]
      ring
    rw [hu]
    exact h₃)
  rw [av_mul] at hg
  unfold X Y at hseg hg
  linarith only [hseg, hg, hx', hy']


/-- Slopes are the actual integral, not selected endpoint-dependent values. -/
def coeff (ψ : ℝ ≃o ℝ) (δ b : ℝ) (x y : Fin d → ℝ) (i : Fin d) : ℝ :=
  av (fun t => calibrated δ b (arc ψ x y t) i)

lemma cont_calibrated (hb : 0 < b) (ψ : ℝ ≃o ℝ) (δ : ℝ) (x y : Fin d → ℝ) (i : Fin d) :
    Continuous (fun t => calibrated δ b (arc ψ x y t) i) := by
  have hF : Continuous (fun t => angF (lamC d) (arc ψ x y t)) := by
    unfold angF
    have hp : Continuous (fun t => ∏ j, (cosh (arc ψ x y t j))⁻¹) := by
      apply continuous_finsetProd (f := fun j t => (cosh (arc ψ x y t j))⁻¹)
      intro j _
      have hj : Continuous (fun t => cosh (arc ψ x y t j)) :=
        Real.continuous_cosh.comp (arc_cont ψ x y j)
      exact hj.inv₀ fun t => (cosh_pos _).ne'
    exact (hp.const_mul (√(lamC d))).arsinh
  have ht : Continuous tanh :=
    continuous_iff_continuousAt.mpr fun t => (tanh_deriv t).continuousAt
  have hh := height_cont hb δ (yStar d)
  have hΔ : Continuous (fun t => height δ b (yStar d) (angF (lamC d) (arc ψ x y t)) -
      height δ b (yStar d) (arc ψ x y t i)) :=
    (hh.comp hF).sub (hh.comp (arc_cont ψ x y i))
  exact (((ht.comp hF).const_mul (d : ℝ)).mul (ht.comp (arc_cont ψ x y i))).mul hΔ.rexp

lemma arc_deriv {ψ : ℝ ≃o ℝ} (hψ : Chart ψ δ b (yStar d))
    (x y : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun u => arc ψ x y u i)
      ((exp (height δ b (yStar d) (arc ψ x y t i)))⁻¹ * (ψ (y i) - ψ (x i))) t := by
  let z := fun u : ℝ => ψ (x i) + u * (ψ (y i) - ψ (x i))
  have hlin : HasDerivAt z (ψ (y i) - ψ (x i)) t := by
    simpa [z] using ((hasDerivAt_id t).mul_const (ψ (y i) - ψ (x i))).const_add (ψ (x i))
  have hi : HasDerivAt (fun u => ψ.symm u)
      (exp (height δ b (yStar d) (ψ.symm (z t))))⁻¹ (z t) :=
    HasDerivAt.of_local_left_inverse ψ.symm.continuous.continuousAt (hψ _)
      (exp_pos _).ne' (Filter.Eventually.of_forall fun u => ψ.apply_symm_apply u)
  exact hi.comp t hlin

/-- Physical derivative along a nonlinear differentiable path. -/
lemma curve_deriv (hd : 2 ≤ d) (z : ℝ → Fin d → ℝ) (v : Fin d → ℝ) (t : ℝ)
    (hv : ∀ i, HasDerivAt (fun u => z u i) (v i) t) :
    HasDerivAt (fun u => angF (lamC d) (z u))
      (-slotAvg (fun i => slope (z t) i * v i)) t := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let s := fun u => ∏ i, (cosh (z u i))⁻¹
  have hs : HasDerivAt s (s t * -∑ i, tanh (z t i) * v i) t := by
    have hl : ∀ i ∈ (univ : Finset (Fin d)),
        HasDerivAt (fun u => log (cosh (z u i))) (tanh (z t i) * v i) t :=
      fun i _ => (log_cosh_deriv _).comp t (hv i)
    have h := (HasDerivAt.fun_sum hl).neg.exp
    have he : s = (fun u => exp (-∑ i, log (cosh (z u i)))) :=
      funext fun u => prod_sech_eq_exp (z u)
    rw [he]
    exact h
  have he : -slotAvg (fun i => slope (z t) i * v i) =
      (√(1 + (√(lamC d) * s t) ^ 2))⁻¹ *
        (√(lamC d) * (s t * -∑ i, tanh (z t i) * v i)) := by
    unfold slotAvg slope
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, mul_div_cancel₀ _ hd0.ne']
    unfold angF s
    rw [tanh_arsinh]
    ring
  rw [he]
  simpa only [angF, s, smul_eq_mul] using
    (hs.const_mul (√(lamC d))).arsinh

lemma response_deriv {ψ : ℝ ≃o ℝ} (hd : 2 ≤ d) (hψ : Chart ψ δ b (yStar d))
    (x y : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun u => ψ (angF (lamC d) (arc ψ x y u)))
      (-slotAvg (fun i => calibrated δ b (arc ψ x y t) i * (ψ (y i) - ψ (x i)))) t := by
  let z := arc ψ x y
  let v := fun i => (exp (height δ b (yStar d) (z t i)))⁻¹ * (ψ (y i) - ψ (x i))
  have h := (hψ (angF (lamC d) (z t))).comp t
    (curve_deriv hd z v t (fun i => arc_deriv hψ x y i t))
  rw [mul_neg, ← slotAvg_mul] at h
  have hv : (fun i => calibrated δ b (z t) i * (ψ (y i) - ψ (x i))) =
      (fun i => exp (height δ b (yStar d) (angF (lamC d) (z t))) * (slope (z t) i * v i)) := by
    funext i
    unfold calibrated v
    rw [exp_sub, div_eq_mul_inv]
    ring
  change HasDerivAt _ (-slotAvg (fun i => calibrated δ b (z t) i * (ψ (y i) - ψ (x i)))) t
  rw [hv]
  exact h

/-- Signed transport for live parents, including absent child slots. -/
theorem signed_transport {ψ : ℝ ≃o ℝ} (hd : 2 ≤ d) (hb : 0 < b)
    (hψ : Chart ψ δ b (yStar d)) (x y : Fin d → ℝ) :
    ψ (angF (lamC d) y) - ψ (angF (lamC d) x) =
      -slotAvg (fun i => coeff ψ δ b x y i * (ψ (y i) - ψ (x i))) := by
  let f := fun t => ψ (angF (lamC d) (arc ψ x y t))
  let v := fun t i => calibrated δ b (arc ψ x y t) i * (ψ (y i) - ψ (x i))
  have hv : ∀ i, Continuous (fun t => v t i) := fun i =>
    (cont_calibrated hb ψ δ x y i).mul continuous_const
  have he : av (fun t => -slotAvg (v t)) = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := fun t => -slotAvg (v t))
      (fun t _ => response_deriv hd hψ x y t) ((slot_cont v hv).neg.intervalIntegrable _ _)
  have h₀ : arc ψ x y 0 = x := by funext i; simp [arc]
  have h₁ : arc ψ x y 1 = y := by funext i; simp [arc]
  have hn : av (fun t => -slotAvg (v t)) = -av (fun t => slotAvg (v t)) :=
    intervalIntegral.integral_neg
  unfold f at he
  rw [h₀, h₁, hn, av_slot v hv] at he
  rw [← he]
  simp only [v, coeff, av, intervalIntegral.integral_mul_const]

/-- High moments persist on a whole real chord with two warm endpoints.
No pointwise gap estimate is required for this assertion. -/
theorem warm_chord {p : ℕ} (hd : 2 ≤ d) {ψ : ℝ ≃o ℝ}
    (hδ : 0 < δ) (hs : δ ≤ speed 2) (hb : 2 / yStar d ≤ b)
    (hg : (p : ℝ) * (speed (yStar d / 2) + δ) ^ 2 * cosh 1 ^ 2 ≤ δ * b)
    {x y : Fin d → ℝ} (hx : ∀ i, |x i - yStar d| ≤ 1 / b)
    (hy : ∀ i, |y i - yStar d| ≤ 1 / b) :
    slotAvg (fun i => coeff ψ δ b x y i ^ p) ≤ 1 := by
  have hc := yStar_pos hd
  have hb0 : 0 < b := (by positivity : 0 < 2 / yStar d).trans_le hb
  let a := fun t => calibrated δ b (arc ψ x y t)
  have ha : ∀ i, Continuous (fun t => a t i) := cont_calibrated hb0 ψ δ x y
  have hr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, arc ψ x y t i ∈ region b (yStar d) := by
    intro t ht i
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp (hx i)
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp (hy i)
    exact arc_mem (x := x) (y := y) (i := i)
      ⟨by linarith only [hx₁], by linarith only [hx₂]⟩
      ⟨by linarith only [hy₁], by linarith only [hy₂]⟩ ht
  have hp : ∀ i, coeff ψ δ b x y i ^ p ≤ av (fun t => a t i ^ p) := by
    intro i
    apply av_convex (ha i) isClosed_Ici _ (convexOn_pow p)
    intro t ht
    have h₁ := tanh_positive (region_pos hc hb (hr t ht i))
    have h₂ := tanh_positive (angF_positive hd (arc ψ x y t))
    change 0 ≤ calibrated δ b (arc ψ x y t) i
    unfold calibrated slope
    positivity
  refine (slotAvg_mono hp).trans ?_
  let w := fun t i => a t i ^ p
  have hw : ∀ i, Continuous (fun t => w t i) := fun i => (ha i).pow p
  change slotAvg (fun i => av (fun t => w t i)) ≤ 1
  rw [← av_slot w hw, ← av_const 1]
  apply av_mono (slot_cont w hw) continuous_const
  intro t ht
  apply warm_moment_of_scale hd hδ hs hb hg
  intro i
  obtain ⟨h₁, h₂⟩ := hr t ht i
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩


/-- The three real estimates of (U5), where E denotes B². -/
def Control (δ b : ℝ) (u : Fin d → ℝ) (E : ℝ) : Prop :=
  slotAvg (fun i => u i ^ 2) ≤ 1 - E / (48 * gapDen d) ∧
  (∀ i, (u i - 1) ^ 2 ≤ 9 * (d : ℝ) ^ 3 * E) ∧
  0 ≤ 1 - slotAvg u ∧
  1 - slotAvg u ≤ (2 * (d : ℝ) * (5 * d + 4) + d * δ * b / 2) * E

theorem live_control {ψ : ℝ ≃o ℝ} (hd : 2 ≤ d) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 4)
    (hgap : δ ≤ 1 / (64 * (d : ℝ) ^ 2 * gapDen d)) (hb : 0 < b)
    (hψ : Chart ψ δ b (yStar d)) {x y : Fin d → ℝ} (hx : Box x) (hy : Box y) :
    Control δ b (coeff ψ δ b x y) (energy x + energy y) := by
  let a := fun t => calibrated δ b (arc ψ x y t)
  let E := fun t => energy (arc ψ x y t)
  let B := energy x + energy y
  let K := 2 * (d : ℝ) * (5 * d + 4) + d * δ * b / 2
  have ha : ∀ i, Continuous (fun t => a t i) := cont_calibrated hb ψ δ x y
  have hE : Continuous E := cont_energy ψ x y
  have hK : 0 ≤ K := by unfold K; positivity
  have hup : ∀ t ∈ Set.Icc (0 : ℝ) 1, E t ≤ B := fun _ ht => arc_energy_upper ψ x y ht
  have hpath : ∀ t ∈ Set.Icc (0 : ℝ) 1, Box (arc ψ x y t) :=
    fun _ ht i => arc_mem (x := x) (y := y) (hx i) (hy i) ht
  have h3 := fun t ht => calibrated_loss hd hδ hsmall hgap hb _ (hpath t ht)
  have hh : ∀ z ∈ Set.Icc (0 : ℝ) 2, height δ b (yStar d) z ≤ 1 / 2 :=
    fun _ hz => (height_box hδ hb (yStar_mem hd) hz).trans (by linarith only [hsmall])
  have hlow : B / 24 ≤ av E := arc_energy_lower hd hδ hb hψ hh hx hy
  have hmean : av (fun t => 1 - slotAvg (a t)) = 1 - slotAvg (coeff ψ δ b x y) := by
    rw [av_sub continuous_const (slot_cont a ha), av_const, av_slot a ha]
    all_goals rfl
  have hcm : Continuous (fun t => 1 - slotAvg (a t)) :=
    continuous_const.sub (slot_cont a ha)
  refine ⟨?_, ?_, ?_, ?_⟩
  · let w := fun t i => a t i ^ 2
    have hw : ∀ i, Continuous (fun t => w t i) := fun i => (ha i).pow 2
    have hj : slotAvg (fun i => coeff ψ δ b x y i ^ 2) ≤
        slotAvg (fun i => av (fun t => w t i)) :=
      slotAvg_mono fun i => av_square (ha i)
    rw [← av_slot w hw] at hj
    have hq : Continuous (fun t => 1 - E t / (2 * gapDen d)) :=
      continuous_const.sub (hE.div_const _)
    have h := av_mono (slot_cont w hw) hq (fun t ht => (h3 t ht).1)
    rw [av_sub continuous_const (hE.div_const (2 * gapDen d)), av_const, av_div] at h
    refine (hj.trans h).trans (sub_le_sub_left ?_ _)
    calc
      _ = (B / 24) / (2 * gapDen d) := by unfold B; ring
      _ ≤ _ := div_le_div_of_nonneg_right hlow (mul_nonneg (by norm_num) (gapDen_pos hd).le)
  · intro i
    have hs : Continuous (fun t => a t i - 1) := (ha i).sub continuous_const
    have h := av_square hs
    rw [av_sub (ha i) continuous_const, av_const] at h
    refine h.trans ?_
    have hc : Continuous (fun t => (a t i - 1) ^ 2) :=
      ((ha i).sub continuous_const).pow 2
    have h' := av_mono hc (continuous_const (y := 9 * (d : ℝ) ^ 3 * B)) (fun t ht =>
      ((h3 t ht).2.1 i).trans (mul_le_mul_of_nonneg_left (hup t ht) (by positivity)))
    rw [av_const] at h'
    exact h'
  · have h := av_mono (continuous_const (y := (0 : ℝ))) hcm
      (fun t ht => (h3 t ht).2.2.1)
    rw [av_const, hmean] at h
    exact h
  · have h := av_mono hcm (continuous_const (y := K * B)) (fun t ht =>
      (h3 t ht).2.2.2.trans (mul_le_mul_of_nonneg_left (hup t ht) hK))
    rw [av_const, hmean] at h
    exact h

lemma energy_box (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : Box x) : energy x ≤ 4 := by
  apply slotAvg_le_const hd
  intro i
  obtain ⟨hl, hu⟩ := yStar_mem hd
  have h : |x i - yStar d| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [(hx i).1, hu], by linarith only [(hx i).2, hl]⟩
  have hs : (x i - yStar d) ^ 2 ≤ (2 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using h)
  linarith only [hs]

theorem deleted_control (hd : 2 ≤ d) (hδ : 0 < δ) (hb : 0 < b)
    {x y : Fin d → ℝ} (hx : Box x) (hy : Box y) :
    Control δ b (fun _ : Fin d => 0) (energy x + energy y + 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith only [hd2]
  have hE : 1 ≤ energy x + energy y + 1 := le_add_of_nonneg_left
    (add_nonneg (energy_nonneg _) (energy_nonneg _))
  have hG : 1 ≤ gapDen d := by
    have h := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_cosh (2 : ℝ)) (n := 4)) hd1
    unfold gapDen
    linarith only [h]
  have hK : 1 ≤ 2 * (d : ℝ) * (5 * d + 4) + d * δ * b / 2 := by
    have hl : 1 ≤ 2 * (d : ℝ) * (5 * d + 4) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hd1]) (by linarith only [hd1])
    exact hl.trans (le_add_of_nonneg_right (by positivity))
  unfold Control
  rw [slotAvg_const hd, slotAvg_const hd]
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · have h : (energy x + energy y + 1) / (48 * gapDen d) ≤ 1 :=
      (div_le_one (by have hg := gapDen_pos hd; positivity)).mpr
        (by linarith only [energy_box hd hx, energy_box hd hy, hG])
    norm_num
    linarith only [h]
  · intro i
    have h : 1 ≤ 9 * (d : ℝ) ^ 3 * (energy x + energy y + 1) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd1)) hE
    simpa using h
  · simpa using one_le_mul_of_one_le_of_one_le hK hE

/-- A common parent gate; two profiles may have very different child slots. -/
def gated (live : Bool) (z : Fin d → ℝ) : ℝ :=
  if live then angF (lamC d) z else 0

def row (live : Bool) (ψ : ℝ ≃o ℝ) (δ b : ℝ) (x y : Fin d → ℝ) : Fin d → ℝ :=
  if live then coeff ψ δ b x y else fun _ => 0

/-- Appendix D.3 (U5) with the same parent availability on both sides.
For a common deletion the radius has the additional summand one. -/
theorem calibrated_chord {ψ : ℝ ≃o ℝ} (hd : 2 ≤ d) (hδ : 0 < δ)
    (hsmall : δ ≤ 1 / 4) (hgap : δ ≤ 1 / (64 * (d : ℝ) ^ 2 * gapDen d)) (hb : 0 < b)
    (hψ : Chart ψ δ b (yStar d)) (live : Bool) {x y : Fin d → ℝ} (hx : Box x) (hy : Box y) :
    Control δ b (row live ψ δ b x y) (energy x + energy y + if live then 0 else 1) ∧
    ψ (gated live y) - ψ (gated live x) =
      -slotAvg (fun i => row live ψ δ b x y i * (ψ (y i) - ψ (x i))) := by
  cases live with
  | false =>
    refine ⟨deleted_control hd hδ hb hx hy, ?_⟩
    simp [gated, row, slotAvg]
  | true =>
    refine ⟨?_, signed_transport hd hb hψ x y⟩
    simpa [row] using live_control hd hδ hsmall hgap hb hψ hx hy

/-- The exact signed identity cannot cover a forced change of parent
availability: take identical child tuples. No choice of coefficients helps. -/
theorem different_gate_impossible (hd : 2 ≤ d) (ψ : ℝ ≃o ℝ)
    (x a : Fin d → ℝ) :
    ψ (gated true x) - ψ (gated false x) ≠
      -slotAvg (fun i => a i * (ψ (x i) - ψ (x i))) := by
  have h := sub_pos.mpr (ψ.strictMono (angF_positive hd x))
  simpa [gated, slotAvg] using h.ne'

end CriticalCounting.AngularLoss.Chord


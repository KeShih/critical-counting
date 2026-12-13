import CriticalCounting.HardCore.Forecast.NeutralDecay
import CriticalCounting.HardCore.Forecast.WarmMoment

/-!
# Pointwise calibrated loss for the critical hard-core update (Appendix D.3, U3)

The parent offset has a first-order sign reversal. Apply the mean-value
theorem to the parent plus the mean offset, and take the supporting line
of the height at the *reflected* parent. Keep the varying exponential
weight inside the covariance term, which is quadratic. This argument uses
no expansion of the physical recursion or calibrated exponential.

The estimates include zero-valued child slots on the closed angular box.
They concern the real slopes before chord integration; they are not the
two-chart, deleted-parent or lifted analytic estimates.

Integration notes (review). Scope of `calibrated_loss`. For d ≥ 2, 0 < δ ≤ min(1/4, 1/(64 d² gapDen d)) (the bound 1/4 already follows from the second), every b > 0, and every y ∈ [0,2]^d (a superset of the physical angular box [0, arsinh √λ_c]^d, with deleted children encoded as angle 0), the real calibrated slopes u_i = a_i·exp(h(F−y*) − h(y_i−y*)) satisfy the three bounds of Appendix D.3 (U3): E_i u_i² ≤ 1 − H²/(2 gapDen d); (u_i − 1)² ≤ 9d³H² for each i; and 0 ≤ 1 − E_i u_i ≤ (2d(5d+4) + dδb/2)·H². Here H² = energy y = E_i (y_i − y*)², F = angF (lamC d) y and h(z) = (δ/b) log cosh(bz). The first two constants do not depend on δ, b or P. With b = B·P, B > 0 and P ≥ 1, the last coefficient is at most (2d(5d+4) + dδB/2)·P. That is the paper's C·P·H_y², with C depending only on d, δ and B, but this rescaling is not stated as a Lean theorem. If in addition δ ≤ speed 2, B ≥ 2/yStar d, B ≥ (speed(yStar d/2)+δ)²·cosh²1/δ and b = B·p with p : ℕ, p ≥ 1, then `warm_moment` (U4) also applies to the same `calibrated δ b`, but no combined statement is proved here. The parent is always live. The module does not cover a deleted or different parent availability, the chord-integrated two-chart estimate (U5) and its lower bound, lifted or complex versions ((U6)–(U9)), the column contraction, or any downstream counting theorem. Internally the mean correction is bounded by 2dδH² rather than the paper's CδV; this suffices for (U3). The chord-integrated (U5) is proved in `CalibratedChord.lean`.

Contributed through the Dot helper handoff resumed-forecast-20261213/U3 (polished source, sha256 a8ae8e7f...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.AngularLoss.Warm

open Real Finset

/-- The parent offset cancels the mean child offset to first order. -/
theorem reflected_offset {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    |angF (lamC d) y - yStar d + slotAvg (fun i => y i - yStar d)| ≤
      2 * (d : ℝ) * energy y := by
  let X := fun i => y i - yStar d
  let f := fun r => angF (lamC d) (along y r) + r * slotAvg X
  let f' := fun r => -slotAvg (fun i => slope (along y r) i * X i) + slotAvg X
  have hder : ∀ r, HasDerivAt f (f' r) r := by
    intro r
    have hm : HasDerivAt (fun s => s * slotAvg X) (slotAvg X) r := by
      simpa only [one_mul] using (hasDerivAt_id' r).mul_const (slotAvg X)
    exact (hasDerivAt_slope hd (fun _ => yStar d) X r).add hm
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope f f' (by norm_num : (0 : ℝ) < 1)
    (fun r _ => (hder r).continuousAt.continuousWithinAt) (fun r _ => hder r)
  have hz : along y 0 = fun _ => yStar d := by funext i; simp [along]
  have h0 : f 0 = yStar d := by simp [f, hz, angF_yStar hd]
  have h1 : f 1 = angF (lamC d) y + slotAvg X := by simp [f, along_one]
  rw [h1, h0, sub_zero, div_one] at hs
  have he : slotAvg (fun i => (slope (along y t) i - 1) * X i) =
      -(angF (lamC d) y - yStar d + slotAvg X) := by
    simp_rw [sub_mul, one_mul]
    rw [slotAvg_sub]
    unfold f' at hs
    linarith only [hs]
  have hn := energy_nonneg y
  have hE : energy (along y t) ≤ energy y := by
    rw [along_energy]
    exact mul_le_of_le_one_left hn (pow_le_one₀ ht.1.le ht.2.le)
  have ha := (slope_deviation_mean hd (along y t)).trans
    (mul_le_mul_of_nonneg_left hE (by positivity))
  have h := slotAvg_cs (fun i => slope (along y t) i - 1) X
  rw [he, neg_sq] at h
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  exact h.trans ((mul_le_mul_of_nonneg_right ha hn).trans_eq (by ring))

/-! ### Supporting lines, Lipschitz bound and quadratic growth of the height -/

private lemma log_cosh_tangent (z x : ℝ) :
    log (cosh z) - log (cosh x) ≤ tanh z * (z - x) := by
  rcases lt_trichotomy z x with h | h | h
  · have hc := log_cosh_convex.le_slope_of_hasDerivAt (Set.mem_univ z)
      (Set.mem_univ x) h (log_cosh_deriv z)
    rw [slope_def_field] at hc
    linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hc]
  · subst x; simp
  · have hc := log_cosh_convex.slope_le_of_hasDerivAt (Set.mem_univ x)
      (Set.mem_univ z) h (log_cosh_deriv z)
    rw [slope_def_field] at hc
    exact (div_le_iff₀ (sub_pos.mpr h)).mp hc

lemma height_tangent {δ b : ℝ} (hδ : 0 < δ) (hb : 0 < b) (c z x : ℝ) :
    height δ b c z - height δ b c x ≤ δ * tanh (b * (z - c)) * (z - x) := by
  unfold height
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    (log_cosh_tangent (b * (z - c)) (b * (x - c))) (div_pos hδ hb).le).trans_eq ?_
  field_simp
  ring

private lemma coeff_bound {δ : ℝ} (hδ : 0 < δ) (v w : ℝ) :
    δ * tanh v * w ≤ δ * |w| := by
  calc
    _ ≤ |δ * tanh v * w| := le_abs_self _
    _ = δ * |tanh v| * |w| := by rw [abs_mul, abs_mul, abs_of_pos hδ]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hδ.le (abs_tanh_lt_one _).le) (abs_nonneg _)

lemma height_lipschitz {δ b : ℝ} (hδ : 0 < δ) (hb : 0 < b) (c z x : ℝ) :
    |height δ b c z - height δ b c x| ≤ δ * |z - x| := by
  refine abs_le.mpr ⟨?_, (height_tangent hδ hb c z x).trans (coeff_bound hδ _ _)⟩
  have h := (height_tangent hδ hb c x z).trans (coeff_bound hδ _ _)
  rw [abs_sub_comm x z] at h
  linarith only [h]

lemma height_nonneg {δ b : ℝ} (hδ : 0 < δ) (hb : 0 < b) (c x : ℝ) :
    0 ≤ height δ b c x :=
  mul_nonneg (div_pos hδ hb).le (log_nonneg (one_le_cosh _))

lemma height_box {δ b c x : ℝ} (hδ : 0 < δ) (hb : 0 < b)
    (hc : c ∈ Set.Icc (0 : ℝ) 2) (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    height δ b c x ≤ 2 * δ := by
  have hd : |x - c| ≤ 2 := abs_le.mpr
    ⟨by linarith only [hx.1, hc.2], by linarith only [hx.2, hc.1]⟩
  have h := (height_lipschitz hδ hb c x c).trans (mul_le_mul_of_nonneg_left hd hδ.le)
  rw [show height δ b c c = 0 by simp [height], sub_zero, mul_comm δ] at h
  exact (le_abs_self _).trans h

private lemma log_cosh_quad (x : ℝ) : log (cosh x) ≤ x ^ 2 / 2 := by
  let f := fun t : ℝ => t ^ 2 / 2 - log (cosh t)
  have hd : ∀ t, HasDerivAt f (t - tanh t) t := by
    intro t
    have h : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have hu := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2
      rw [show ((1 : ℝ) * t + t * 1) / 2 = t by ring] at hu
      simp only [sq]
      exact hu
    exact h.sub (log_cosh_deriv t)
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (f' := fun t => t - tanh t) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have h := tanh_sq_dist t 0
    rw [tanh_zero, sub_zero, sub_zero] at h
    exact sub_nonneg.mpr (le_of_sq_le_sq h ht0)
  have h := hm Set.self_mem_Ici (show |x| ∈ Set.Ici (0 : ℝ) from abs_nonneg x) (abs_nonneg x)
  simpa [f, cosh_abs, sub_nonneg] using h

lemma height_quadratic {δ b : ℝ} (hδ : 0 < δ) (hb : 0 < b) (c x : ℝ) :
    height δ b c x ≤ δ * b / 2 * (x - c) ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (log_cosh_quad (b * (x - c)))
    (div_pos hδ hb).le).trans_eq ?_
  field_simp

/-- The log correction applied to the physical slope. -/
def correction {d : ℕ} (δ b : ℝ) (y : Fin d → ℝ) (i : Fin d) : ℝ :=
  height δ b (yStar d) (angF (lamC d) y) - height δ b (yStar d) (y i)

/-- Reflection makes the average linear term quadratic, independently of b. -/
theorem correction_mean {d : ℕ} (hd : 2 ≤ d) {δ b : ℝ}
    (hδ : 0 < δ) (hb : 0 < b) (y : Fin d → ℝ) :
    slotAvg (correction δ b y) ≤ 2 * (d : ℝ) * δ * energy y := by
  let c := yStar d
  let F := angF (lamC d) y
  let z := 2 * c - F
  let X := fun i => y i - c
  have he : height δ b c F = height δ b c z := by
    unfold height
    rw [show b * (z - c) = -(b * (F - c)) by unfold z; ring, cosh_neg]
  have ht : ∀ i, correction δ b y i ≤
      δ * tanh (b * (z - c)) * ((c - F) - X i) := by
    intro i
    change height δ b c F - height δ b c (y i) ≤ _
    rw [he, show c - F - X i = z - y i by unfold X z; ring]
    exact height_tangent hδ hb c z (y i)
  have h := slotAvg_mono ht
  rw [slotAvg_mul, slotAvg_sub, slotAvg_const hd] at h
  refine (h.trans (coeff_bound hδ _ _)).trans ?_
  rw [show c - F - slotAvg X = -(F - c + slotAvg X) by ring, abs_neg]
  exact (mul_le_mul_of_nonneg_left (reflected_offset hd y) hδ.le).trans_eq (by ring)

/-! ### Pointwise control of the weight, including vanishing physical slopes -/

lemma physical_slope_bounds {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) (i : Fin d)
    (hi : 0 ≤ y i) : 0 ≤ slope y i ∧ slope y i ≤ (d : ℝ) := by
  have ha : 0 ≤ tanh (y i) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr hi) (cosh_pos _).le
  have hf := (tanh_positive (angF_positive hd y)).le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  unfold slope
  exact ⟨mul_nonneg (mul_nonneg hd0 hf) ha,
    (mul_le_of_le_one_right (mul_nonneg hd0 hf) (tanh_lt_one _).le).trans
      (mul_le_of_le_one_right hd0 (tanh_lt_one _).le)⟩

private def gauge {d : ℕ} (y : Fin d → ℝ) (i : Fin d) : ℝ :=
  √(2 * ((y i - yStar d) ^ 2 + energy y))

private lemma gauge_sq {d : ℕ} (y : Fin d → ℝ) (i : Fin d) :
    gauge y i ^ 2 = 2 * ((y i - yStar d) ^ 2 + energy y) := by
  have hn := energy_nonneg y
  unfold gauge
  exact sq_sqrt (by positivity)

private lemma gauge_mean {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    slotAvg (fun i => gauge y i ^ 2) = 4 * energy y := by
  simp_rw [gauge_sq]
  rw [slotAvg_mul, slotAvg_add, slotAvg_const hd]
  unfold energy
  ring

/-- The exponential tangent at both endpoints works even when a = 0. -/
private lemma exp_motion {D a u t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ D)
    (hu : u = a * exp t) (ht : t ≤ 1 / 2) :
    0 ≤ u ∧ u ≤ 2 * D ∧ |u - a| ≤ 2 * D * |t| := by
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg ha (exp_pos _).le
  have he : u * exp (-t) = a := by
    rw [hu, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hu1 := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg t) hu0
  rw [he] at hu1
  have hu2 : u ≤ 2 * D := by
    linarith only [hu1, mul_le_mul_of_nonneg_left ht hu0, ha']
  refine ⟨hu0, hu2, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := mul_le_mul_of_nonneg_left (add_one_le_exp t) ha
    rw [← hu] at h
    have h' := (mul_le_mul_of_nonneg_left (neg_le_abs t) ha).trans
      (mul_le_mul_of_nonneg_right (show a ≤ 2 * D by linarith only [ha, ha']) (abs_nonneg _))
    linarith only [h, h']
  · have h := (mul_le_mul_of_nonneg_left (le_abs_self t) hu0).trans
      (mul_le_mul_of_nonneg_right hu2 (abs_nonneg _))
    linarith only [hu1, h]

private lemma slot_control {d : ℕ} (hd : 2 ≤ d) {δ b : ℝ}
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 4) (hb : 0 < b) (y : Fin d → ℝ)
    (i : Fin d) (hi : 0 ≤ y i) :
    0 ≤ calibrated δ b y i ∧ calibrated δ b y i ≤ 2 * (d : ℝ) ∧
    |calibrated δ b y i - 1| ≤ 3 / 2 * (d : ℝ) * gauge y i ∧
    |correction δ b y i| ≤ δ * gauge y i := by
  let F := angF (lamC d) y
  have hg : 0 ≤ gauge y i := sqrt_nonneg _
  have hu : |F - y i| ≤ gauge y i := by
    refine abs_le_of_sq_le_sq ?_ hg
    rw [gauge_sq]
    have hF : (F - yStar d) ^ 2 ≤ energy y := angF_sq_neutral hd y
    linarith only [hF, sq_nonneg (F - yStar d + (y i - yStar d))]
  have hl : |correction δ b y i| ≤ δ * gauge y i :=
    (height_lipschitz hδ hb (yStar d) F (y i)).trans (mul_le_mul_of_nonneg_left hu hδ.le)
  have ht : correction δ b y i ≤ 1 / 2 := by
    have hf := angF_mem_Ico hd y
    have h := height_box hδ hb (yStar_mem hd)
      (show angF (lamC d) y ∈ Set.Icc (0 : ℝ) 2 from ⟨hf.1, hf.2.le⟩)
    unfold correction
    linarith only [h, hsmall, height_nonneg hδ hb (yStar d) (y i)]
  obtain ⟨ha, ha'⟩ := physical_slope_bounds hd y i hi
  obtain ⟨hp, hq, hm⟩ := exp_motion ha ha' (u := calibrated δ b y i) rfl ht
  refine ⟨hp, hq, ?_, hl⟩
  have hs : |slope y i - 1| ≤ (d : ℝ) * gauge y i := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, gauge_sq]
    exact (slope_deviation hd y i).trans_eq (by ring)
  have hl' := hl.trans (mul_le_mul_of_nonneg_right hsmall hg)
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hl' (by positivity))
  exact ((abs_sub_le _ (slope y i) _).trans (add_le_add hm' hs)).trans_eq (by ring)

/-- Squared version of the pointwise motion estimate in (U3). -/
theorem calibrated_deviation {d : ℕ} (hd : 2 ≤ d) {δ b : ℝ}
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 4) (hb : 0 < b) (y : Fin d → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 2) (i : Fin d) :
    (calibrated δ b y i - 1) ^ 2 ≤ 9 * (d : ℝ) ^ 3 * energy y := by
  have hi := (slot_control hd hδ hsmall hb y i (hy i).1).2.2.1
  have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs, mul_pow, gauge_sq] at h
  have hE : (y i - yStar d) ^ 2 ≤ (d : ℝ) * energy y := by
    rw [← energy_sum hd y]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (y j - yStar d)) (mem_univ i)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hg := le_mul_of_one_le_left (energy_nonneg y) hd1
  have ht := mul_le_mul_of_nonneg_left (add_le_add hE hg)
    (sq_nonneg (3 / 2 * (d : ℝ)))
  linarith only [h, ht]

/-! ### Covariance and the uniform second-moment loss -/

/-- Keep the varying multiplier in the expectation, paying only quadratic
energy. This also bounds the absolute value of the averaged covariance. -/
theorem correction_covariance {d : ℕ} (hd : 2 ≤ d) {δ b : ℝ}
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 4) (hb : 0 < b) (y : Fin d → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 2) :
    slotAvg (fun i => |(calibrated δ b y i ^ 2 - 1) * correction δ b y i|) ≤
      6 * (d : ℝ) * (2 * d + 1) * δ * energy y := by
  let u := calibrated δ b y
  have ht : ∀ i, |(u i ^ 2 - 1) * correction δ b y i| ≤
      (3 / 2 * (d : ℝ) * (2 * d + 1) * δ) * gauge y i ^ 2 := by
    intro i
    obtain ⟨hp, hq, hu, hl⟩ := slot_control hd hδ hsmall hb y i (hy i).1
    have hx : |u i + 1| ≤ 2 * (d : ℝ) + 1 := by
      rw [abs_of_nonneg (show 0 ≤ u i + 1 from add_nonneg hp (by norm_num))]
      exact add_le_add hq le_rfl
    rw [show u i ^ 2 - 1 = (u i + 1) * (u i - 1) by ring, abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hx hu (abs_nonneg _) (by positivity)) hl
      (abs_nonneg _) (by have hg : 0 ≤ gauge y i := sqrt_nonneg _; positivity)).trans_eq (by ring)
  have h := slotAvg_mono ht
  rw [slotAvg_mul, gauge_mean hd] at h
  exact h.trans_eq (by ring)

private lemma exp_square (a t : ℝ) :
    (a * exp t) ^ 2 - a ^ 2 ≤ 2 * ((a * exp t) ^ 2 * t) := by
  have he : (a * exp t) ^ 2 * exp (-(2 * t)) = a ^ 2 := by
    rw [mul_pow, sq (exp t), ← exp_add, mul_assoc, ← exp_add,
      show t + t + -(2 * t) = 0 by ring, exp_zero, mul_one]
  have h := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (2 * t)) (sq_nonneg (a * exp t))
  rw [he] at h
  linarith only [h]

/-- Uniform preservation of half the neutral gap, for every height scale. -/
theorem calibrated_gap {d : ℕ} (hd : 2 ≤ d) {δ b : ℝ}
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 4)
    (hgap : δ ≤ 1 / (64 * (d : ℝ) ^ 2 * gapDen d)) (hb : 0 < b)
    (y : Fin d → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 2) :
    slotAvg (fun i => calibrated δ b y i ^ 2) ≤ 1 - energy y / (2 * gapDen d) := by
  let u := calibrated δ b y
  let ℓ := correction δ b y
  have ht : ∀ i, u i ^ 2 - slope y i ^ 2 ≤
      2 * (ℓ i + |(u i ^ 2 - 1) * ℓ i|) := by
    intro i
    have he : u i ^ 2 - slope y i ^ 2 ≤ 2 * (u i ^ 2 * ℓ i) := exp_square (slope y i) (ℓ i)
    linarith only [he, le_abs_self ((u i ^ 2 - 1) * ℓ i)]
  have h := slotAvg_mono ht
  rw [slotAvg_sub, slotAvg_mul, slotAvg_add] at h
  have hn := energy_nonneg y
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [hd2]
  have hg := gapDen_pos hd
  have hbound : 2 * (2 * (d : ℝ) * δ * energy y + 6 * (d : ℝ) * (2 * d + 1) * δ * energy y) ≤
      32 * (d : ℝ) ^ 2 * δ * energy y := by
    linarith only [mul_nonneg (sub_nonneg.mpr hd2)
      (show 0 ≤ (d : ℝ) * δ * energy y by positivity)]
  have hpay : 32 * (d : ℝ) ^ 2 * δ * energy y ≤ energy y / (2 * gapDen d) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * gapDen d)).mpr
    have hm := (le_div_iff₀ (by positivity : 0 < 64 * (d : ℝ) ^ 2 * gapDen d)).mp hgap
    linarith only [mul_le_mul_of_nonneg_right hm hn]
  have hsum := add_le_add (correction_mean hd hδ hb y) (correction_covariance hd hδ hsmall hb y hy)
  have hl := (h.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))).trans
    (hbound.trans hpay)
  have hid : energy y / gapDen d = 2 * (energy y / (2 * gapDen d)) := by
    field_simp
  change slotAvg (fun i => u i ^ 2) ≤ _
  linarith only [hl, hid, slope_gap hd y hy]

/-- The first moment is the sole pointwise U3 bound retaining a factor b. -/
theorem calibrated_drift_upper {d : ℕ} (hd : 2 ≤ d) {δ b : ℝ}
    (hδ : 0 < δ) (hb : 0 < b) (y : Fin d → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 2) :
    1 - slotAvg (calibrated δ b y) ≤
      (2 * (d : ℝ) * (5 * d + 4) + d * δ * b / 2) * energy y := by
  have ht : ∀ i, slope y i - calibrated δ b y i ≤
      ((d : ℝ) * δ * b / 2) * (y i - yStar d) ^ 2 := by
    intro i
    obtain ⟨ha, ha'⟩ := physical_slope_bounds hd y i (hy i).1
    have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (correction δ b y i)) ha
    have h0 := mul_nonneg ha (height_nonneg hδ hb (yStar d) (angF (lamC d) y))
    have hc := mul_le_mul ha' (height_quadratic hδ hb (yStar d) (y i))
      (height_nonneg hδ hb _ _) (Nat.cast_nonneg _)
    unfold correction at hu
    unfold calibrated
    linarith only [hu, h0, hc]
  have h := slotAvg_mono ht
  rw [slotAvg_sub, slotAvg_mul] at h
  change slotAvg (slope y) - slotAvg (calibrated δ b y) ≤
    ((d : ℝ) * δ * b / 2) * energy y at h
  linarith only [h, (slope_mean_drift hd y).2]

/-- Appendix D.3, (U3), with explicit d-dependent constants. For b = B P
and P ≥ 1, the drift coefficient is at most [2d(5d+4) + dδB/2] P.
The same δ is compatible with (U4) by additionally requiring δ ≤ speed 2. -/
theorem calibrated_loss {d : ℕ} (hd : 2 ≤ d) {δ b : ℝ}
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 4)
    (hgap : δ ≤ 1 / (64 * (d : ℝ) ^ 2 * gapDen d)) (hb : 0 < b)
    (y : Fin d → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 2) :
    slotAvg (fun i => calibrated δ b y i ^ 2) ≤ 1 - energy y / (2 * gapDen d) ∧
    (∀ i, (calibrated δ b y i - 1) ^ 2 ≤ 9 * (d : ℝ) ^ 3 * energy y) ∧
    0 ≤ 1 - slotAvg (calibrated δ b y) ∧
    1 - slotAvg (calibrated δ b y) ≤
      (2 * (d : ℝ) * (5 * d + 4) + d * δ * b / 2) * energy y := by
  have hg := calibrated_gap hd hδ hsmall hgap hb y hy
  refine ⟨hg, calibrated_deviation hd hδ hsmall hb y hy, ?_,
    calibrated_drift_upper hd hδ hb y hy⟩
  have hn := div_nonneg (energy_nonneg y) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (gapDen_pos hd).le)
  linarith only [mean_drift_identity hd (calibrated δ b y), hg, hn,
    slotAvg_sq_nonneg (fun i => calibrated δ b y i - 1)]

end CriticalCounting.AngularLoss.Warm

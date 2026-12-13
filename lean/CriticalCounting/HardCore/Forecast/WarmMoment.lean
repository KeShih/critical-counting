import CriticalCounting.HardCore.Forecast.AngularLoss
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-!
# Warm high moments of the calibrated physical slopes (Appendix D, U4)

The parent factor in the calibrated slope is increasing in the output angle.
The output itself is maximal at the constant tuple of the same mean. On a
warm interval, calibration makes the P-th power of the remaining child factor
concave, so the same replacement increases the mean of those powers.
No centered-exponential expansion or asymptotic remainder is needed here.

Integration notes (review). `warm_moment` is the pointwise (U4) of Appendix D.3 (paper line
1238) for the paper's own objects: `slotAvg` = `E_i`, `slope` = `a_i = d tanh F tanh y_i` at
`λ_c(d)`, `height δ b y*` = `h(· − y*)` with `h(z) = (δ/b) log cosh(bz)`, `calibrated` =
`a#_i = a_i e^{h(F − y*) − h(X_i)}`, `b = B·P`, warm = `max_i |y_i − y*| ≤ 1/b`. It holds for
every natural `P ≥ 1` (the paper takes `P = ⌈L⌉ + 6`) with explicit `P`-independent constants:
`0 < δ ≤ 1/(sinh 2 cosh 2)` and `B ≥ max(2/y*, (2/sinh y* + δ)² cosh²1/δ)`, chosen after `δ`
(e.g. `δ = 1/(sinh 2 cosh 2)`, `B = 150d`); equality holds at `y = y*`. The proof is a
Jensen/concavity argument, not the paper's centered-exponential Taylor bound; it uses only the
fixed point, `E_i a_i² ≤ 1` and RMS contraction, not (U3). Not covered here (the chord version is proved in
`CalibratedChord.lean`, `Chord.warm_chord`): the chord-integrated
slopes of line 1262 ("(U4) persists when both tuples are warm"; extension by monotonicity of
`Ψ` and convexity of `x^P`), the Hölder/Minkowski step of line 1329, any complex/lifted/tube
version, and rows with other slot counts or deleted slots (warmness excludes deleted slots).

Contributed through the Dot helper handoff forecast-prelim-20261213; rechecked here.
-/

noncomputable section

namespace CriticalCounting.AngularLoss.Warm

open Real Finset

/-! ### A reusable curvature criterion and finite Jensen inequality -/

lemma concave_exp_of_log_curvature {I : Set ℝ} (hI : Convex ℝ I)
    {p : ℝ} (hp : 0 ≤ p) {L L' L'' : ℝ → ℝ}
    (h₁ : ∀ x ∈ I, HasDerivAt L (L' x) x)
    (h₂ : ∀ x ∈ I, HasDerivAt L' (L'' x) x)
    (hc : ∀ x ∈ I, L'' x + p * L' x ^ 2 ≤ 0) :
    ConcaveOn ℝ I (fun x => exp (p * L x)) := by
  let f := fun x => exp (p * L x)
  let f' := fun x => f x * (p * L' x)
  let f'' := fun x => f' x * (p * L' x) + f x * (p * L'' x)
  have h₃ : ∀ x ∈ I, HasDerivAt f (f' x) x :=
    fun x hx => ((h₁ x hx).const_mul p).exp
  have h₄ : ∀ x ∈ I, HasDerivAt f' (f'' x) x :=
    fun x hx => (h₃ x hx).mul ((h₂ x hx).const_mul p)
  refine concaveOn_of_hasDerivWithinAt2_nonpos hI (f := f) (f' := f') (f'' := f'')
    (fun x hx => (h₃ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h₃ x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (h₄ x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have he : f'' x = p * f x * (L'' x + p * L' x ^ 2) := by unfold f'' f'; ring
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp (exp_pos _).le) (hc x (interior_subset hx))

private lemma avg_weights {d : ℕ} (hd : 2 ≤ d) :
    (∑ _ : Fin d, (d : ℝ)⁻¹) = 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd0.ne']

private lemma avg_eq {d : ℕ} (y : Fin d → ℝ) :
    slotAvg y = ∑ i, (d : ℝ)⁻¹ • y i := by
  simp only [slotAvg, smul_eq_mul, inv_mul_eq_div]
  rw [Finset.sum_div]

lemma avg_mem {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ} (hI : Convex ℝ I)
    (y : Fin d → ℝ) (hy : ∀ i, y i ∈ I) : slotAvg y ∈ I := by
  rw [avg_eq]
  exact hI.sum_mem (w := fun _ : Fin d => (d : ℝ)⁻¹) (fun _ _ => by positivity)
    (avg_weights hd) (fun i _ => hy i)

lemma avg_concave {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ I f) (y : Fin d → ℝ) (hy : ∀ i, y i ∈ I) :
    slotAvg (fun i => f (y i)) ≤ f (slotAvg y) := by
  rw [avg_eq, avg_eq]
  exact hf.le_map_sum (w := fun _ : Fin d => (d : ℝ)⁻¹) (p := y) (fun _ _ => by positivity)
    (avg_weights hd) (fun i _ => hy i)

/-! ### Logarithmic derivatives and the coherent output comparison -/

lemma tanh_deriv (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) (cosh_pos _).ne'
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq] at h
  rw [show tanh = fun z => sinh z / cosh z from funext tanh_eq_sinh_div_cosh]
  exact h

lemma tanh_positive {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr hx) (cosh_pos _)

lemma log_cosh_deriv (x : ℝ) : HasDerivAt (fun t => log (cosh t)) (tanh x) x := by
  rw [tanh_eq_sinh_div_cosh]
  exact (hasDerivAt_cosh x).log (cosh_pos x).ne'

lemma log_cosh_convex : ConvexOn ℝ Set.univ (fun t => log (cosh t)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (f' := tanh) (f'' := fun t => 1 / cosh t ^ 2)
    (fun x _ => (log_cosh_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (log_cosh_deriv x).hasDerivWithinAt)
    (fun x _ => (tanh_deriv x).hasDerivWithinAt) ?_
  intro x _
  exact div_nonneg (by norm_num) (sq_nonneg _)

lemma angF_coherent {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    angF (lamC d) y ≤ angF (lamC d) (fun _ : Fin d => slotAvg y) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hJ : log (cosh (slotAvg y)) ≤ slotAvg (fun i => log (cosh (y i))) := by
    rw [avg_eq, avg_eq]
    exact log_cosh_convex.map_sum_le (w := fun _ : Fin d => (d : ℝ)⁻¹) (p := y)
      (fun _ _ => by positivity) (avg_weights hd) (fun _ _ => Set.mem_univ _)
  unfold angF
  apply arsinh_le_arsinh.mpr
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [prod_sech_eq_exp, prod_sech_eq_exp, exp_le_exp, neg_le_neg_iff,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm]
  exact (le_div_iff₀ hd0).mp hJ

/-- Derivative of log(tanh x) on the positive half-line. -/
def speed (x : ℝ) : ℝ := 1 / (sinh x * cosh x)

def accel (x : ℝ) : ℝ :=
  -(cosh x ^ 2 + sinh x ^ 2) / (sinh x * cosh x) ^ 2

lemma speed_pos {x : ℝ} (hx : 0 < x) : 0 < speed x :=
  one_div_pos.mpr (mul_pos (sinh_pos_iff.mpr hx) (cosh_pos x))

lemma speed_anti {x z : ℝ} (hx : 0 < x) (hxz : x ≤ z) : speed z ≤ speed x := by
  have hz := hx.trans_le hxz
  apply one_div_le_one_div_of_le (mul_pos (sinh_pos_iff.mpr hx) (cosh_pos x))
  apply mul_le_mul (sinh_le_sinh.mpr hxz) _ (cosh_pos _).le (sinh_pos_iff.mpr hz).le
  rwa [cosh_le_cosh, abs_of_pos hx, abs_of_pos hz]

lemma log_tanh_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => log (tanh t)) (speed x) x := by
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos x
  have he : 1 / cosh x ^ 2 / tanh x = speed x := by
    unfold speed
    rw [tanh_eq_sinh_div_cosh]
    field_simp
  rw [← he]
  exact (tanh_deriv x).log (tanh_positive hx).ne'

lemma speed_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt speed (accel x) x := by
  have h := ((hasDerivAt_sinh x).mul (hasDerivAt_cosh x)).inv
    (mul_pos (sinh_pos_iff.mpr hx) (cosh_pos x)).ne'
  rw [← sq, ← sq] at h
  unfold speed accel
  simp only [one_div]
  exact h

lemma accel_nonpos (x : ℝ) : accel x ≤ 0 := by
  unfold accel
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

/-! ### Calibration and the child power -/

/-- h(t-c), where c is the neutral angle. -/
def height (δ b c t : ℝ) : ℝ := δ / b * log (cosh (b * (t - c)))

def parentLog (δ b c t : ℝ) : ℝ := log (tanh t) + height δ b c t

def childLog (δ b c t : ℝ) : ℝ := log (tanh t) - height δ b c t

def childSpeed (δ b c t : ℝ) : ℝ := speed t - δ * tanh (b * (t - c))

def childAccel (δ b c t : ℝ) : ℝ := accel t - δ * b / cosh (b * (t - c)) ^ 2

lemma height_deriv {b : ℝ} (hb : 0 < b) (δ c x : ℝ) :
    HasDerivAt (height δ b c) (δ * tanh (b * (x - c))) x := by
  have hl : HasDerivAt (fun t => b * (t - c)) b x := by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul b
  have h := ((log_cosh_deriv (b * (x - c))).comp x hl).const_mul (δ / b)
  have he : δ / b * (tanh (b * (x - c)) * b) = δ * tanh (b * (x - c)) := by
    field_simp
  rw [he] at h
  exact h

lemma childSpeed_deriv {b x : ℝ} (hx : 0 < x) (δ c : ℝ) :
    HasDerivAt (childSpeed δ b c) (childAccel δ b c x) x := by
  have hl : HasDerivAt (fun t => b * (t - c)) b x := by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul b
  have h := (speed_deriv hx).sub (((tanh_deriv (b * (x - c))).comp x hl).const_mul δ)
  have he : δ * (1 / cosh (b * (x - c)) ^ 2 * b) = δ * b / cosh (b * (x - c)) ^ 2 := by ring
  rw [he] at h
  exact h

lemma parent_mono {δ b : ℝ} (hδ : 0 < δ) (hs : δ ≤ speed 2) (hb : 0 < b) (c : ℝ) :
    MonotoneOn (parentLog δ b c) (Set.Ioc 0 2) := by
  have hd : ∀ x ∈ Set.Ioc (0 : ℝ) 2,
      HasDerivAt (parentLog δ b c) (speed x + δ * tanh (b * (x - c))) x :=
    fun x hx => (log_tanh_deriv hx.1).add (height_deriv hb δ c x)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
    (f' := fun x => speed x + δ * tanh (b * (x - c)))
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hm : x ∈ Set.Ioc (0 : ℝ) 2 := interior_subset hx
  have h := mul_le_mul_of_nonneg_left (neg_one_lt_tanh (b * (x - c))).le hδ.le
  linarith only [h, hs, speed_anti hm.1 hm.2]

/-- The warm interval centered at c. -/
def region (b c : ℝ) := Set.Icc (c - 1 / b) (c + 1 / b)

lemma region_convex (b c : ℝ) : Convex ℝ (region b c) := convex_Icc _ _

lemma region_bounds {b c x : ℝ} (hc : 0 < c) (hb : 2 / c ≤ b) (hx : x ∈ region b c) :
    c / 2 ≤ x ∧ |b * (x - c)| ≤ 1 := by
  have hb0 : 0 < b := (by positivity : 0 < 2 / c).trans_le hb
  have hr : 1 / b ≤ c / 2 := (div_le_iff₀ hb0).mpr
    (by linarith only [(div_le_iff₀ hc).mp hb])
  have ha : |x - c| ≤ 1 / b :=
    abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  refine ⟨by linarith only [hx.1, hr], ?_⟩
  rw [abs_mul, abs_of_pos hb0, mul_comm]
  exact (le_div_iff₀ hb0).mp ha

lemma region_pos {b c x : ℝ} (hc : 0 < c) (hb : 2 / c ≤ b) (hx : x ∈ region b c) : 0 < x :=
  (half_pos hc).trans_le (region_bounds hc hb hx).1

lemma child_curvature {δ b c p x : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hp : 0 ≤ p)
    (hb : 2 / c ≤ b) (hg : p * (speed (c / 2) + δ) ^ 2 * cosh 1 ^ 2 ≤ δ * b)
    (hx : x ∈ region b c) :
    childAccel δ b c x + p * childSpeed δ b c x ^ 2 ≤ 0 := by
  obtain ⟨hlo, hw⟩ := region_bounds hc hb hx
  have hs := speed_anti (half_pos hc) hlo
  have hc2 : cosh (b * (x - c)) ^ 2 ≤ cosh 1 ^ 2 :=
    pow_le_pow_left₀ (cosh_pos _).le (cosh_le_cosh.mpr (by simpa using hw)) 2
  have hsize : childSpeed δ b c x ^ 2 ≤ (speed (c / 2) + δ) ^ 2 := by
    unfold childSpeed
    apply sq_le_sq'
    · have h := mul_le_mul_of_nonneg_left (tanh_lt_one (b * (x - c))).le hδ.le
      linarith only [h, speed_pos (half_pos hc), speed_pos (region_pos hc hb hx)]
    · have h := mul_le_mul_of_nonneg_left (neg_one_lt_tanh (b * (x - c))).le hδ.le
      linarith only [h, hs]
  have hbound : p * childSpeed δ b c x ^ 2 ≤ δ * b / cosh (b * (x - c)) ^ 2 := by
    apply (le_div_iff₀ (pow_pos (cosh_pos _) 2)).mpr
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsize hp) hc2 (sq_nonneg _)
      (mul_nonneg hp (sq_nonneg _))).trans hg
  unfold childAccel
  linarith only [hbound, accel_nonpos x]

/-- On the warm interval, the p-th power of the calibrated child factor
is concave, even with an arbitrary multiplicative normalization exp(K). -/
theorem power_concave {δ b c p : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hp : 0 ≤ p)
    (hb : 2 / c ≤ b) (hg : p * (speed (c / 2) + δ) ^ 2 * cosh 1 ^ 2 ≤ δ * b) (K : ℝ) :
    ConcaveOn ℝ (region b c) (fun x => exp (p * (K + childLog δ b c x))) := by
  have hb0 : 0 < b := (by positivity : 0 < 2 / c).trans_le hb
  refine concave_exp_of_log_curvature (region_convex b c) hp
    (L' := childSpeed δ b c) (L'' := childAccel δ b c) ?_ ?_ ?_
  · intro x hx
    exact ((log_tanh_deriv (region_pos hc hb hx)).sub (height_deriv hb0 δ c x)).const_add K
  · intro x hx
    exact childSpeed_deriv (region_pos hc hb hx) δ c
  · intro x hx
    exact child_curvature hc hδ hp hb hg hx

/-! ### Application to the actual calibrated update -/

lemma angF_positive {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) : 0 < angF (lamC d) y :=
  arsinh_pos_iff.mpr (mul_pos (sqrt_pos.mpr (lamC_pos hd)) (prod_sech_pos y))

lemma height_le {δ b c x z : ℝ} (hδ : 0 < δ) (hb : 0 < b) (h : |x - c| ≤ |z - c|) :
    height δ b c x ≤ height δ b c z := by
  unfold height
  apply mul_le_mul_of_nonneg_left _ (div_pos hδ hb).le
  apply Real.log_le_log (cosh_pos _)
  rw [cosh_le_cosh, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma coherent_log_nonpos {d : ℕ} (hd : 2 ≤ d) {δ b : ℝ}
    (hδ : 0 < δ) (hb : 0 < b) {μ : ℝ} (hμ : 0 < μ) :
    log (d : ℝ) + parentLog δ b (yStar d) (angF (lamC d) (fun _ : Fin d => μ)) +
      childLog δ b (yStar d) μ ≤ 0 := by
  let z : Fin d → ℝ := fun _ => μ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ht := tanh_positive (angF_positive hd z)
  have hu := tanh_positive hμ
  have hq : ((d : ℝ) * tanh (angF (lamC d) z) * tanh μ) ^ 2 ≤ 1 := by
    have h := slope_gap_nonneg hd (fun _ : Fin d => μ)
    unfold slope at h
    rw [slotAvg_const hd] at h
    exact sub_nonneg.mp h
  have ha : (d : ℝ) * tanh (angF (lamC d) z) * tanh μ ≤ 1 := by
    exact le_of_sq_le_sq (by rw [one_pow]; exact hq) (by norm_num)
  have hl := Real.log_nonpos (mul_pos (mul_pos hd0 ht) hu).le ha
  rw [Real.log_mul (mul_pos hd0 ht).ne' hu.ne', Real.log_mul hd0.ne' ht.ne'] at hl
  have hr : (angF (lamC d) z - yStar d) ^ 2 ≤ (μ - yStar d) ^ 2 := by
    have h := angF_sq_neutral hd (fun _ : Fin d => μ)
    unfold energy at h
    rw [slotAvg_const hd] at h
    exact h
  have he := height_le hδ hb (sq_le_sq.mp hr)
  change log (d : ℝ) + parentLog δ b (yStar d) (angF (lamC d) z) +
    childLog δ b (yStar d) μ ≤ 0
  unfold parentLog childLog
  linarith only [hl, he]

/-- The calibrated physical slope aᵢ exp(h(F−y*)−h(yᵢ−y*)). -/
def calibrated {d : ℕ} (δ b : ℝ) (y : Fin d → ℝ) (i : Fin d) : ℝ :=
  slope y i * exp (height δ b (yStar d) (angF (lamC d) y) - height δ b (yStar d) (y i))

lemma calibrated_pow {d : ℕ} (hd : 2 ≤ d) (p : ℕ) (δ b : ℝ) (y : Fin d → ℝ)
    (i : Fin d) (hi : 0 < y i) :
    calibrated δ b y i ^ p =
      exp ((p : ℝ) * (log (d : ℝ) + parentLog δ b (yStar d) (angF (lamC d) y) +
        childLog δ b (yStar d) (y i))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have he : log (d : ℝ) + parentLog δ b (yStar d) (angF (lamC d) y) +
      childLog δ b (yStar d) (y i) =
        log (d : ℝ) + log (tanh (angF (lamC d) y)) + log (tanh (y i)) +
        (height δ b (yStar d) (angF (lamC d) y) - height δ b (yStar d) (y i)) := by
    unfold parentLog childLog
    ring
  rw [he, exp_nat_mul, exp_add, exp_add, exp_add, exp_log hd0,
    exp_log (tanh_positive (angF_positive hd y)), exp_log (tanh_positive hi)]
  rfl

/-- High-moment bound, stated directly with the inverse warm radius b. -/
theorem warm_moment_of_scale {d p : ℕ} (hd : 2 ≤ d) {δ b : ℝ}
    (hδ : 0 < δ) (hs : δ ≤ speed 2) (hb : 2 / yStar d ≤ b)
    (hg : (p : ℝ) * (speed (yStar d / 2) + δ) ^ 2 * cosh 1 ^ 2 ≤ δ * b)
    (y : Fin d → ℝ) (hy : ∀ i, |y i - yStar d| ≤ 1 / b) :
    slotAvg (fun i => calibrated δ b y i ^ p) ≤ 1 := by
  have hc := yStar_pos hd
  have hb0 : 0 < b := (by positivity : 0 < 2 / yStar d).trans_le hb
  have hr : ∀ i, y i ∈ region b (yStar d) := by
    intro i
    obtain ⟨hl, hu⟩ := abs_le.mp (hy i)
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hμ := region_pos hc hb (avg_mem hd (region_convex _ _) y hr)
  let z : Fin d → ℝ := fun _ => slotAvg y
  let K := log (d : ℝ) + parentLog δ b (yStar d) (angF (lamC d) y)
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  have hJ := avg_concave hd (power_concave hc hδ hp hb hg K) y hr
  have hpar := parent_mono hδ hs hb0 (yStar d)
    (show angF (lamC d) y ∈ Set.Ioc (0 : ℝ) 2 from
      ⟨angF_positive hd y, (angF_mem_Ico hd y).2.le⟩)
    (show angF (lamC d) z ∈ Set.Ioc (0 : ℝ) 2 from
      ⟨angF_positive hd z, (angF_mem_Ico hd z).2.le⟩)
    (angF_coherent hd y)
  have hl : K + childLog δ b (yStar d) (slotAvg y) ≤ 0 := by
    unfold K
    exact (add_le_add (add_le_add le_rfl hpar) le_rfl).trans (coherent_log_nonpos hd hδ hb0 hμ)
  have he : (fun i => calibrated δ b y i ^ p) =
      (fun i => exp ((p : ℝ) * (K + childLog δ b (yStar d) (y i)))) := by
    funext i
    exact calibrated_pow hd p δ b y i (region_pos hc hb (hr i))
  rw [he]
  exact hJ.trans (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hp hl))

/-- Appendix D (U4), with explicit choices independent of the moment order.
Take δ small first and then B large; b=Bp with p a positive natural number. -/
theorem warm_moment {d p : ℕ} (hd : 2 ≤ d) (hp : 1 ≤ p) {δ B : ℝ}
    (hδ : 0 < δ) (hs : δ ≤ speed 2) (hB : 2 / yStar d ≤ B)
    (hgain : (speed (yStar d / 2) + δ) ^ 2 * cosh 1 ^ 2 / δ ≤ B)
    (y : Fin d → ℝ) (hy : ∀ i, |y i - yStar d| ≤ 1 / (B * (p : ℝ))) :
    slotAvg (fun i => calibrated δ (B * p) y i ^ p) ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hc := yStar_pos hd
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ 2 / yStar d).trans hB
  have hb := hB.trans (le_mul_of_one_le_right hB0 hp1)
  refine warm_moment_of_scale hd hδ hs hb ?_ y hy
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp hgain) hp0]

end CriticalCounting.AngularLoss.Warm

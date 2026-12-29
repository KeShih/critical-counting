import CriticalCounting.HardCore.Contraction
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Angular loss at the critical hard-core update (Appendix D, U1)

Normalize the vacancies by their neutral value. Insert one more factor
so their sum is their cardinality. For any slot x, the product of the
other factors is at most exp (1 - x); hence the full product is at most
4x/(1+x)². The added factor can be negative and is treated separately.

Integration notes (review). This is the pointwise (U1) of Appendix D (line 845) for the paper's
objects: `a_i = −d ∂_i F = d tanh F tanh y_i` (`slope`), `H_y² = E_i (y_i − y*)²` (`energy`),
with explicit constants depending only on `d` (`c = 1/(45 cosh(2)^4 d)`); the box `[0,2]^d`
contains the paper's angle range. `a_i ≥ 0` is not stated as a lemma. The segment, masked and
tilted variants of (U1) used later in Appendix D are not covered.

Contributed through the Dot helper handoff forecast-prelim-20261213; rechecked here.
-/

noncomputable section

namespace CriticalCounting.AngularLoss

open Real Finset

/-- One-slot quantitative AM--GM. The factor v, not one of the selected
slots, is allowed to have either sign. No division by a slot is needed. -/
lemma product_deficit {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) {v : ℝ}
    (hs : v + ∑ i, x i = (d : ℝ) + 1) (j : Fin d) (hj : x j ≤ 2) :
    (x j - 1) ^ 2 ≤ 9 * (1 - v * ∏ i, x i) := by
  have hxj := hx j
  have hprod : v * (∏ i, x i) ≤ x j * exp (1 - x j) := by
    rcases le_total v 0 with hv | hv
    · exact (mul_nonpos_of_nonpos_of_nonneg hv (prod_nonneg fun i _ => hx i)).trans
        (mul_nonneg hxj (exp_pos _).le)
    let z := Function.update x j v
    have hz : ∀ i, 0 ≤ z i := by
      intro i
      by_cases hi : i = j
      · subst i; simpa [z] using hv
      · simpa [z, hi] using hx i
    have hsum : ∑ i, (z i - 1) = 1 - x j := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      unfold z
      rw [sum_update_of_mem (mem_univ j)]
      rw [sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ j) x] at hs
      linarith only [hs]
    have hfac : v * (∏ i, x i) = x j * ∏ i, z i := by
      unfold z
      rw [prod_update_of_mem (mem_univ j), prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j) x]
      ring
    rw [hfac, ← hsum, exp_sum]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => hz i) fun i _ => by
      linarith only [add_one_le_exp (z i - 1)]) hxj
  have hsq : (1 + x j) ^ 2 ≤ 4 * exp (x j - 1) := by
    have h : 1 + x j ≤ 2 * exp ((x j - 1) / 2) := by
      linarith only [add_one_le_exp ((x j - 1) / 2)]
    calc
      _ ≤ (2 * exp ((x j - 1) / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      _ = 4 * exp (x j - 1) := by
        rw [mul_pow, sq (exp _), ← exp_add, add_halves]; norm_num
  have ht : v * (∏ i, x i) * (1 + x j) ^ 2 ≤ 4 * x j := by
    calc
      _ ≤ x j * exp (1 - x j) * (4 * exp (x j - 1)) :=
        mul_le_mul hprod hsq (sq_nonneg _) (mul_nonneg hxj (exp_pos _).le)
      _ = 4 * x j * (exp (1 - x j) * exp (x j - 1)) := by ring
      _ = 4 * x j := by rw [← exp_add, show 1 - x j + (x j - 1) = 0 by ring, exp_zero, mul_one]
  have hq : (x j - 1) ^ 2 ≤ (1 + x j) ^ 2 * (1 - v * ∏ i, x i) := by
    linarith only [ht]
  have hp : 0 ≤ 1 - v * ∏ i, x i :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hq) (by positivity)
  have hr : (1 + x j) ^ 2 ≤ 9 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ x j + 4 by linarith)]
  exact hq.trans (mul_le_mul_of_nonneg_right hr hp)

/-- The normalized vacancies xᵢ and the balancing factor v. -/
def vac {d : ℕ} (p : Fin d → ℝ) (i : Fin d) : ℝ :=
  (d : ℝ) / ((d : ℝ) - 1) * (1 - p i)

def extra {d : ℕ} (p : Fin d → ℝ) : ℝ :=
  ((d : ℝ) * ∑ i, p i - 1) / ((d : ℝ) - 1)

lemma vac_normalization {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) :
    extra p + ∑ i, vac p i = (d : ℝ) + 1 ∧
    extra p * (∏ i, vac p i) =
      lamC d * (∏ i, (1 - p i)) * ((d : ℝ) * ∑ i, p i - 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  constructor
  · unfold vac extra
    rw [← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp
    ring
  · unfold vac extra lamC
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, div_pow, pow_succ]
    field_simp

lemma vac_bounds {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) (i : Fin d)
    (hp : p i ∈ Set.Icc (0 : ℝ) 1) :
    vac p i ∈ Set.Icc (0 : ℝ) 2 ∧
    (p i - 1 / (d : ℝ)) ^ 2 ≤ (vac p i - 1) ^ 2 ∧
    (vac p i - 1) ^ 2 ≤ 4 * (p i - 1 / (d : ℝ)) ^ 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  let a := (d : ℝ) / ((d : ℝ) - 1)
  have ha : 1 ≤ a := (le_div_iff₀ hd1).mpr (by linarith)
  have ha2 : a ≤ 2 := (div_le_iff₀ hd1).mpr (by linarith)
  have ha0 : 0 ≤ a := by linarith
  have hx : 0 ≤ vac p i := mul_nonneg ha0 (sub_nonneg.mpr hp.2)
  have hx2 : vac p i ≤ 2 :=
    (mul_le_of_le_one_right ha0 (sub_le_self _ hp.1)).trans ha2
  have hid : vac p i - 1 = -a * (p i - 1 / (d : ℝ)) := by
    unfold vac a
    field_simp
    ring
  refine ⟨⟨hx, hx2⟩, ?_⟩
  rw [hid, mul_pow, neg_sq]
  exact ⟨le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ha),
    mul_le_mul_of_nonneg_right (by nlinarith : a ^ 2 ≤ 4) (sq_nonneg _)⟩

/-- Occupancy-level quantitative strengthening of gap_ineq. -/
theorem gap_ineq_quad {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (j : Fin d) :
    (p j - 1 / (d : ℝ)) ^ 2 ≤
      9 * (1 - lamC d * (∏ i, (1 - p i)) * ((d : ℝ) * ∑ i, p i - 1)) := by
  have hx := fun i => vac_bounds hd p i (hp i)
  obtain ⟨hs, he⟩ := vac_normalization hd p
  rw [← he]
  exact (hx j).2.1.trans (product_deficit (vac p) (fun i => (hx i).1.1) hs j (hx j).1.2)

/-- Uniform expectation over the physical slots. -/
def slotAvg {d : ℕ} (z : Fin d → ℝ) : ℝ := (∑ i, z i) / d

/-- The squared deviation H², including the mean as well as the variance. -/
def energy {d : ℕ} (y : Fin d → ℝ) : ℝ := slotAvg fun i => (y i - yStar d) ^ 2

/-- The paper's nonnegative slopes aᵢ = −d ∂ᵢF on the angular box. -/
def slope {d : ℕ} (y : Fin d → ℝ) (i : Fin d) : ℝ :=
  (d : ℝ) * tanh (angF (lamC d) y) * tanh (y i)

/-- Critical occupancy of the parent, before normalization as a probability. -/
def odds {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  lamC d * ∏ i, (1 - tanh (y i) ^ 2)

lemma odds_eq {d : ℕ} (y : Fin d → ℝ) :
    odds y = lamC d * (∏ i, (cosh (y i))⁻¹) ^ 2 := by
  unfold odds
  rw [← Finset.prod_pow]
  exact congrArg (lamC d * ·) (prod_congr rfl fun i _ => one_sub_tanh_sq _)

lemma odds_bounds {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    0 ≤ odds y ∧ odds y ≤ 4 := by
  rw [odds_eq]
  refine ⟨mul_nonneg (lamC_pos hd).le (sq_nonneg _), ?_⟩
  exact (mul_le_of_le_one_right (lamC_pos hd).le
    (pow_le_one₀ (prod_sech_pos y).le (prod_sech_le_one y))).trans (lamC_le_four hd)

lemma slope_gap_identity {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    (1 + odds y) * (1 - slotAvg (fun i => slope y i ^ 2)) =
      1 - odds y * ((d : ℝ) * ∑ i, tanh (y i) ^ 2 - 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ho := (odds_bounds hd y).1
  have ht : tanh (angF (lamC d) y) ^ 2 = odds y / (1 + odds y) := by
    unfold angF
    rw [tanh_arsinh, div_pow, sq_sqrt (by positivity), mul_pow, sq_sqrt (lamC_pos hd).le,
      odds_eq]
  unfold slotAvg slope
  simp_rw [mul_pow, ht]
  rw [← Finset.mul_sum]
  field_simp
  ring

lemma yStar_mem {d : ℕ} (hd : 2 ≤ d) : yStar d ∈ Set.Icc (0 : ℝ) 2 := by
  have h := angF_mem_Ico hd (fun _ : Fin d => yStar d)
  rw [angF_yStar hd] at h
  exact ⟨h.1, h.2.le⟩

lemma tanh_yStar_sq {d : ℕ} (hd : 2 ≤ d) : tanh (yStar d) ^ 2 = 1 / (d : ℝ) := by
  rw [tanh_yStar hd, div_pow, sq_sqrt (by positivity), one_pow]

/-- Squared deviation in angle is bounded by the squared deviation in
occupancy throughout the closed physical box, including failed slots. -/
lemma angle_by_occupancy {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    (x - yStar d) ^ 2 ≤ (cosh 2) ^ 4 * d * (tanh x ^ 2 - 1 / (d : ℝ)) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hy := yStar_mem hd
  have hc : ∀ t ∈ Set.Icc (0 : ℝ) 2, cosh t ≤ cosh 2 := by
    intro t ht
    rw [cosh_le_cosh, abs_of_nonneg ht.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact ht.2
  have hc1 := cosh_pos x
  have hc2 := cosh_pos (yStar d)
  have he : sinh (x - yStar d) =
      cosh x * cosh (yStar d) * (tanh x - tanh (yStar d)) := by
    rw [sinh_sub, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    field_simp
  have haux : |x - yStar d| ≤ cosh 2 ^ 2 * |tanh x - tanh (yStar d)| := by
    calc
      _ ≤ sinh |x - yStar d| := self_le_sinh_iff.mpr (abs_nonneg _)
      _ = cosh x * cosh (yStar d) * |tanh x - tanh (yStar d)| := by
        rw [← abs_sinh, he, abs_mul, abs_of_pos (mul_pos hc1 hc2)]
      _ ≤ _ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hc x hx) (hc _ hy) hc2.le (cosh_pos _).le) (abs_nonneg _)
  have ht : 0 ≤ tanh x := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr hx.1) hc1.le
  have ht0 : 0 ≤ tanh (yStar d) := by rw [tanh_yStar hd]; positivity
  have hmul : 1 ≤ (d : ℝ) * (tanh x + tanh (yStar d)) ^ 2 := by
    calc
      1 = (d : ℝ) * tanh (yStar d) ^ 2 := by rw [tanh_yStar_sq hd]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht0 (le_add_of_nonneg_left ht) 2) hd0.le
  have hquad := pow_le_pow_left₀ (abs_nonneg _) haux 2
  rw [sq_abs, mul_pow, sq_abs, ← pow_mul] at hquad
  calc
    _ ≤ cosh 2 ^ 4 * (tanh x - tanh (yStar d)) ^ 2 := hquad
    _ ≤ cosh 2 ^ 4 * (tanh x - tanh (yStar d)) ^ 2 *
        ((d : ℝ) * (tanh x + tanh (yStar d)) ^ 2) :=
      le_mul_of_one_le_right (by positivity) hmul
    _ = _ := by rw [← tanh_yStar_sq hd]; ring

/-- Explicit reciprocal of the gap coefficient c_d. -/
def gapDen (d : ℕ) : ℝ := 45 * cosh 2 ^ 4 * (d : ℝ)

lemma gapDen_pos {d : ℕ} (hd : 2 ≤ d) : 0 < gapDen d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc := cosh_pos 2
  unfold gapDen
  positivity

/-- The U1 deficit holds even with the maximum slot energy in place of its average. -/
theorem slope_gap_slot {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) (j : Fin d)
    (hj : y j ∈ Set.Icc (0 : ℝ) 2) :
    (y j - yStar d) ^ 2 ≤ gapDen d * (1 - slotAvg (fun i => slope y i ^ 2)) := by
  have h := gap_ineq_quad hd (fun i => tanh (y i) ^ 2)
    (fun i => ⟨sq_nonneg _, tanh_sq_le_one _⟩) j
  change (tanh (y j) ^ 2 - 1 / (d : ℝ)) ^ 2 ≤
    9 * (1 - odds y * ((d : ℝ) * ∑ i, tanh (y i) ^ 2 - 1)) at h
  rw [← slope_gap_identity hd] at h
  obtain ⟨ho, ho'⟩ := odds_bounds hd y
  have hg : 0 ≤ 1 - slotAvg (fun i => slope y i ^ 2) :=
    nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) (by norm_num)) (by linarith)
  have hc := angle_by_occupancy hd hj
  calc
    _ ≤ _ := hc
    _ ≤ cosh 2 ^ 4 * d * (9 * (5 * (1 - slotAvg (fun i => slope y i ^ 2)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith only [ho']) hg) (by norm_num))
    _ = _ := by unfold gapDen; ring

lemma slotAvg_le_const {d : ℕ} (hd : 2 ≤ d) (z : Fin d → ℝ) {r : ℝ} (hz : ∀ i, z i ≤ r) :
    slotAvg z ≤ r := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  apply (div_le_iff₀ hd0).mpr
  calc
    _ ≤ ∑ _i : Fin d, r := Finset.sum_le_sum fun i _ => hz i
    _ = _ := by simp [mul_comm]

/-- Appendix D, first bound of (U1), with c_d = 1/(45d cosh(2)^4). -/
theorem slope_gap {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 2) :
    slotAvg (fun i => slope y i ^ 2) ≤ 1 - energy y / gapDen d := by
  have hg : energy y ≤ gapDen d * (1 - slotAvg (fun i => slope y i ^ 2)) :=
    slotAvg_le_const hd _ (fun i => slope_gap_slot hd y i (hy i))
  have hh : energy y / gapDen d ≤ 1 - slotAvg (fun i => slope y i ^ 2) :=
    (div_le_iff₀ (gapDen_pos hd)).mpr (by rw [mul_comm]; exact hg)
  linarith only [hh]


/-! ## The matching upper bound on the deficit -/

private def damp (t : ℝ) := t * exp (1 - t)

private lemma damp_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ damp t ∧ damp t ≤ 1 ∧ 1 - damp t ≤ (t - 1) ^ 2 := by
  unfold damp
  refine ⟨mul_nonneg ht (exp_pos _).le, ?_, ?_⟩
  · rw [show 1 - t = -(t - 1) by ring, exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (exp_pos _)).mpr (by linarith only [add_one_le_exp (t - 1)])
  · linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (1 - t)) ht]

private lemma damp_step {t a r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (ha : 1 - a ≤ r) :
    1 - damp t * a ≤ (t - 1) ^ 2 + r := by
  obtain ⟨hn, hu, hl⟩ := damp_bounds ht
  have h := (mul_le_mul_of_nonneg_left ha hn).trans (mul_le_of_le_one_left hr hu)
  linarith only [h, hl]

private lemma damp_prod {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) (s : Finset (Fin d)) :
    1 - (∏ i ∈ s, damp (x i)) ≤ ∑ i ∈ s, (x i - 1) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact damp_step (hx i) (sum_nonneg fun _ _ => sq_nonneg _) ih

/-- The reverse AM--GM bound for nonnegative factors. Multiplication by
exp(1−t) does not affect the full product, and makes every factor ≤ 1. -/
lemma product_deficit_upper {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) {v : ℝ}
    (hv : 0 ≤ v) (hs : v + ∑ i, x i = (d : ℝ) + 1) :
    1 - v * (∏ i, x i) ≤ (v - 1) ^ 2 + ∑ i, (x i - 1) ^ 2 := by
  have hprod : damp v * (∏ i, damp (x i)) = v * ∏ i, x i := by
    have he : 1 - v + ∑ i, (1 - x i) = 0 := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith only [hs]
    unfold damp
    rw [prod_mul_distrib, ← exp_sum, mul_mul_mul_comm, ← exp_add, he, exp_zero, mul_one]
  rw [← hprod]
  exact damp_step hv (sum_nonneg fun _ _ => sq_nonneg _) (damp_prod x hx univ)

lemma extra_sq_le {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) :
    (extra p - 1) ^ 2 ≤ (d : ℝ) * ∑ i, (vac p i - 1) ^ 2 := by
  have hc : (∑ i, (vac p i - 1)) ^ 2 ≤ (d : ℝ) * ∑ i, (vac p i - 1) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℝ)) (fun i => vac p i - 1)
  have hs : ∑ i, (vac p i - 1) = -(extra p - 1) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith only [(vac_normalization hd p).1]
  rwa [hs, neg_sq] at hc

/-- One-dimensional contraction for tanh, squared. -/
lemma tanh_sq_dist (x y : ℝ) : (tanh x - tanh y) ^ 2 ≤ (x - y) ^ 2 := by
  let f : ℝ → ℝ := fun t => tanh (y + t * (x - y))
  let f' : ℝ → ℝ := fun t => (x - y) / cosh (y + t * (x - y)) ^ 2
  have hd : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have hl : HasDerivAt (fun t => y + t * (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).mul_const (x - y)).const_add y
    have he := hl.sinh.fun_div hl.cosh (cosh_pos _).ne'
    unfold f f'
    simp only [tanh_eq_sinh_div_cosh]
    let z := y + t * (x - y)
    have hq : cosh z * (x - y) * cosh z - sinh z * (sinh z * (x - y)) = x - y := by
      calc
        _ = (cosh z ^ 2 - sinh z ^ 2) * (x - y) := by ring
        _ = _ := by rw [cosh_sq_sub_sinh_sq, one_mul]
    change HasDerivAt (fun s => sinh (y + s * (x - y)) / cosh (y + s * (x - y)))
      ((cosh z * (x - y) * cosh z - sinh z * (sinh z * (x - y))) / cosh z ^ 2) t at he
    rw [hq] at he
    exact he
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f f' (by norm_num : (0 : ℝ) < 1)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have h1 : f 1 = tanh x := by unfold f; rw [one_mul, show y + (x - y) = x by ring]
  have h0 : f 0 = tanh y := by simp [f]
  rw [sub_zero, div_one, h1, h0] at hc
  rw [← hc]
  unfold f'
  rw [div_pow]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ (one_le_cosh _)))

lemma vac_sq_angle {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) (i : Fin d) :
    (vac (fun k => tanh (y k) ^ 2) i - 1) ^ 2 ≤ 16 * (y i - yStar d) ^ 2 := by
  have hv := (vac_bounds hd (fun k => tanh (y k) ^ 2) i
    ⟨sq_nonneg _, tanh_sq_le_one _⟩).2.2
  have hu : (tanh (y i) + tanh (yStar d)) ^ 2 ≤ 4 := by
    linarith only [tanh_sq_le_one (y i), tanh_sq_le_one (yStar d),
      sq_nonneg (tanh (y i) - tanh (yStar d))]
  rw [← tanh_yStar_sq hd, sq_sub_sq, mul_pow] at hv
  have hm := mul_le_mul hu (tanh_sq_dist (y i) (yStar d)) (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  linarith only [hv, hm]

lemma slotAvg_sq_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ slotAvg (fun i => z i ^ 2) :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma energy_nonneg {d : ℕ} (y : Fin d → ℝ) : 0 ≤ energy y :=
  slotAvg_sq_nonneg (fun i => y i - yStar d)

lemma energy_sum {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    ∑ i, (y i - yStar d) ^ 2 = (d : ℝ) * energy y := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold energy slotAvg
  rw [mul_div_cancel₀ _ hd0.ne']

lemma slope_gap_nonneg {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    0 ≤ 1 - slotAvg (fun i => slope y i ^ 2) := by
  have h := gap_ineq hd (fun i => tanh (y i) ^ 2) (fun _ => tanh_sq_le_one _)
  have hg := slope_gap_identity hd y
  have ho := (odds_bounds hd y).1
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1 + odds y by linarith)
  rw [hg]
  exact sub_nonneg.mpr h

/-- The upper bound needs no box restriction. For a nonpositive balancing
factor the unnormalized gap can be large; the physical one is still ≤ 1. -/
theorem slope_gap_upper {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    1 - slotAvg (fun i => slope y i ^ 2) ≤
      16 * (d : ℝ) * (d + 1) * energy y := by
  let p := fun i => tanh (y i) ^ 2
  have hx : ∀ i, 0 ≤ vac p i := fun i =>
    (vac_bounds hd p i ⟨sq_nonneg _, tanh_sq_le_one _⟩).1.1
  obtain ⟨hs, he⟩ := vac_normalization hd p
  have h : 1 - slotAvg (fun i => slope y i ^ 2) ≤
      (extra p - 1) ^ 2 + ∑ i, (vac p i - 1) ^ 2 := by
    rcases le_total (extra p) 0 with hv | hv
    · have hv' : 1 ≤ (extra p - 1) ^ 2 := by nlinarith only [hv, sq_nonneg (extra p)]
      have hn : 0 ≤ ∑ i, (vac p i - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      linarith only [hv', hn, slotAvg_sq_nonneg (slope y)]
    · have hu := product_deficit_upper (vac p) hx hv hs
      rw [he] at hu
      have hg := le_mul_of_one_le_left (slope_gap_nonneg hd y)
        (le_add_of_nonneg_right (odds_bounds hd y).1)
      rw [slope_gap_identity hd y] at hg
      exact hg.trans hu
  have hsum : (∑ i, (vac p i - 1) ^ 2) ≤ 16 * ((d : ℝ) * energy y) := by
    rw [← energy_sum hd y, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => vac_sq_angle hd y i)
  have ht := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (d : ℝ) + 1 by positivity)
  linarith only [h, extra_sq_le hd p, ht]

/-! ## Individual slope motion and quadratic first-moment drift -/

lemma slotAvg_mono {d : ℕ} {z w : Fin d → ℝ} (h : ∀ i, z i ≤ w i) :
    slotAvg z ≤ slotAvg w :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma slotAvg_mul {d : ℕ} (r : ℝ) (z : Fin d → ℝ) :
    slotAvg (fun i => r * z i) = r * slotAvg z := by
  unfold slotAvg
  rw [← Finset.mul_sum, mul_div_assoc]

lemma slotAvg_add {d : ℕ} (z w : Fin d → ℝ) :
    slotAvg (fun i => z i + w i) = slotAvg z + slotAvg w := by
  unfold slotAvg
  rw [sum_add_distrib, add_div]

lemma slotAvg_sub {d : ℕ} (z w : Fin d → ℝ) :
    slotAvg (fun i => z i - w i) = slotAvg z - slotAvg w := by
  unfold slotAvg
  rw [sum_sub_distrib, sub_div]

lemma slotAvg_const {d : ℕ} (hd : 2 ≤ d) (r : ℝ) :
    slotAvg (fun _ : Fin d => r) = r := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold slotAvg
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma angF_sq_neutral {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    (angF (lamC d) y - yStar d) ^ 2 ≤ energy y := by
  have he := angF_sq_sub_le hd (fun _ : Fin d => yStar d) y
  rw [angF_yStar hd] at he
  exact he

lemma slope_deviation {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) (i : Fin d) :
    (slope y i - 1) ^ 2 ≤
      2 * (d : ℝ) ^ 2 * ((y i - yStar d) ^ 2 + energy y) := by
  let u := tanh (angF (lamC d) y)
  let v := tanh (y i)
  let t := tanh (yStar d)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have he : (d : ℝ) * t ^ 2 = 1 := by unfold t; rw [tanh_yStar_sq hd]; field_simp
  have hi : (u * (v - t)) ^ 2 ≤ (y i - yStar d) ^ 2 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (tanh_sq_le_one _)).trans (tanh_sq_dist _ _)
  have hj : (t * (u - t)) ^ 2 ≤ energy y := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (tanh_sq_le_one _)).trans
      ((tanh_sq_dist _ _).trans (angF_sq_neutral hd y))
  have hq : (u * (v - t) + t * (u - t)) ^ 2 ≤
      2 * ((y i - yStar d) ^ 2 + energy y) := by
    linarith only [hi, hj, sq_nonneg (u * (v - t) - t * (u - t))]
  calc
    _ = ((d : ℝ) * u * v - (d : ℝ) * t ^ 2) ^ 2 := by rw [he]; rfl
    _ = (d : ℝ) ^ 2 * (u * (v - t) + t * (u - t)) ^ 2 := by ring
    _ ≤ (d : ℝ) ^ 2 * (2 * ((y i - yStar d) ^ 2 + energy y)) :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = _ := by ring

/-- The second assertion of (U1) in squared, pointwise form. -/
theorem slope_deviation_max {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) (i : Fin d) :
    (slope y i - 1) ^ 2 ≤ 2 * (d : ℝ) ^ 2 * (d + 1) * energy y := by
  have h : (y i - yStar d) ^ 2 ≤ (d : ℝ) * energy y := by
    rw [← energy_sum hd y]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (y j - yStar d)) (mem_univ i)
  refine (slope_deviation hd y i).trans ?_
  rw [mul_assoc (2 * (d : ℝ) ^ 2), add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by positivity)

lemma slope_deviation_mean {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    slotAvg (fun i => (slope y i - 1) ^ 2) ≤ 4 * (d : ℝ) ^ 2 * energy y := by
  calc
    _ ≤ slotAvg (fun i => 2 * (d : ℝ) ^ 2 * ((y i - yStar d) ^ 2 + energy y)) :=
      slotAvg_mono (slope_deviation hd y)
    _ = _ := by
      rw [slotAvg_mul, slotAvg_add, slotAvg_const hd]
      unfold energy
      ring

lemma mean_drift_identity {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℝ) :
    2 * (1 - slotAvg a) = 1 - slotAvg (fun i => a i ^ 2) +
      slotAvg (fun i => (a i - 1) ^ 2) := by
  have h : (fun i => (a i - 1) ^ 2) = (fun i => a i ^ 2 - 2 * a i + 1) := by
    funext i; ring
  rw [h, slotAvg_add, slotAvg_sub, slotAvg_mul, slotAvg_const hd]
  ring

/-- The final assertion of (U1); no compactness or Taylor argument. -/
theorem slope_mean_drift {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) :
    0 ≤ 1 - slotAvg (slope y) ∧
    1 - slotAvg (slope y) ≤ 2 * (d : ℝ) * (5 * d + 4) * energy y := by
  have he := mean_drift_identity hd (slope y)
  have hn := slope_gap_nonneg hd y
  have hz := slotAvg_sq_nonneg (fun i => slope y i - 1)
  constructor
  · linarith only [he, hn, hz]
  · linarith only [he, slope_gap_upper hd y, slope_deviation_mean hd y]

end CriticalCounting.AngularLoss

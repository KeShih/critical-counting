import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-row prefix-likelihood estimate for Appendix D.3

For x = η + D_t and y_i = η + D_{t+1}(i), the shifted likelihoods of a
fresh word against the raw tape, apply `conditional_row` with the raw slot
probabilities. The increments are centered under the raw slot law, *not*
under the fresh tilt. This is just the local centered-increment inequality,
not the absolute drift estimate or the physical column theorem (U14).
The scalar proof uses the Hellinger lower bound instead of second derivatives.

Integration notes (review). Scope. `conditional_row` is the single-row, deterministic form of the one-step potential bound in Section 1 of the note handoffs/resumed-forecast-20261213/cold/D3-prefix-density.md. With F = `weight` and Λ = `width`, take x = η + D_t, y i = η + D_{t+1}(i) (which needs dν/dP <= K, so that y i <= K + η), u = Y_t, v i = X_t(i), and m = m_t, a single bound for all slots. Let p be the raw slot law, under which the likelihood has mean x and the increments are centered. Then it gives Σ p_i F(y_i)||u + v_i||^2 <= F(x)||u||^2 + (2+16Λ) x m^2. Not proved here: the telescope to the note's integrated estimate (A), which needs filtrations, the tower property and the prefix identity ∫V dν = E_P[D_t V]; the drift bound (C); the bound (D); and any physical identification of the increments or bounds. The paper has no display of this form. The note proposes (A) as an integrated replacement for the paper's pathwise centered-sum tail bound (paper D.3, \"Centered corrected increments have norm O(M_t) ...\"), not as a proof of it. (U19), (U21) and (U14) remain open.

Contributed through the Dot helper handoff resumed-forecast-20261213/cold; rechecked here.
-/

noncomputable section

namespace CriticalCounting.PrefixDensity

open Real Finset
open scoped InnerProductSpace

/-- The cap on unshifted likelihoods is K; η is the positive regularizer. -/
def width (η K : ℝ) : ℝ := 1 + log ((K + η) / η)

/-- The potential before dividing by the width. -/
def pulse (η K x : ℝ) : ℝ := (2 * width η K - log (x / η)) * x

def slope (η K x : ℝ) : ℝ := 2 * width η K - 1 - log (x / η)

def weight (η K x : ℝ) : ℝ := pulse η K x / width η K

variable {η K x y m : ℝ}

lemma width_ge_one (hη : 0 < η) (hK : 0 ≤ K) : 1 ≤ width η K := by
  have h : 1 ≤ (K + η) / η := (one_le_div hη).2 (le_add_of_nonneg_left hK)
  unfold width
  exact le_add_of_nonneg_right (log_nonneg h)

lemma log_bounds (hη : 0 < η) (hx : η ≤ x) (hx' : x ≤ K + η) :
    0 ≤ log (x / η) ∧ log (x / η) ≤ width η K - 1 := by
  constructor
  · exact log_nonneg ((one_le_div hη).2 hx)
  · have h := log_le_log (div_pos (hη.trans_le hx) hη)
      (div_le_div_of_nonneg_right hx' hη.le)
    unfold width
    linarith only [h]

lemma pulse_bounds (hη : 0 < η) (hx : η ≤ x) (hx' : x ≤ K + η) :
    width η K * x ≤ pulse η K x ∧ pulse η K x ≤ 2 * width η K * x := by
  have h := log_bounds hη hx hx'
  have hx0 := hη.le.trans hx
  unfold pulse
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith only [h.2]) hx0
  · exact mul_le_mul_of_nonneg_right (sub_le_self _ h.1) hx0

lemma weight_bounds (hη : 0 < η) (hK : 0 ≤ K) (hx : η ≤ x) (hx' : x ≤ K + η) :
    x ≤ weight η K x ∧ weight η K x ≤ 2 * x := by
  have hw : 0 < width η K := lt_of_lt_of_le zero_lt_one (width_ge_one hη hK)
  obtain ⟨hl, hu⟩ := pulse_bounds hη hx hx'
  unfold weight
  rw [le_div_iff₀ hw, div_le_iff₀ hw]
  constructor <;> linarith only [hl, hu]

private lemma slope_bounds (hη : 0 < η) (hK : 0 ≤ K) (hx : η ≤ x) (hx' : x ≤ K + η) :
    0 ≤ slope η K x ∧ slope η K x ≤ 2 * width η K := by
  obtain ⟨hl, hu⟩ := log_bounds hη hx hx'
  have hw := width_ge_one hη hK
  unfold slope
  constructor <;> linarith only [hl, hu, hw]

/-- The unnormalized entropy gap dominates squared Hellinger distance. -/
lemma entropy_gap (hx : 0 < x) (hy : 0 < y) :
    (√y - √x) ^ 2 ≤ y * (log y - log x) - y + x := by
  have hsx := sqrt_pos.2 hx
  have hsy := sqrt_pos.2 hy
  have h := log_le_sub_one_of_pos (div_pos hsx hsy)
  rw [log_div hsx.ne' hsy.ne', log_sqrt hx.le, log_sqrt hy.le] at h
  have h₁ : (log x / 2 - log y / 2 + 1) * √y ≤ √x :=
    (le_div_iff₀ hsy).mp (by linarith only [h])
  have h₂ := mul_le_mul_of_nonneg_right h₁ hsy.le
  rw [mul_assoc, mul_self_sqrt hy.le] at h₂
  linarith only [h₂, sq_sqrt hx.le, sq_sqrt hy.le]

/-- A tangent bound with enough reserve to absorb the centered cross term. -/
lemma pulse_tangent (hη : 0 < η) (hx : 0 < x) (hy : 0 < y) (K : ℝ) :
    pulse η K y ≤ pulse η K x + slope η K x * (y - x) - (√y - √x) ^ 2 := by
  unfold pulse slope
  rw [log_div hx.ne' hη.ne', log_div hy.ne' hη.ne']
  linarith only [entropy_gap hx hy]

private lemma pulse_diff_le (hη : 0 < η) (hK : 0 ≤ K)
    (hx : η ≤ x) (hx' : x ≤ K + η) (hy : η ≤ y) :
    pulse η K y - pulse η K x ≤ 2 * width η K * |y - x| := by
  have ht := pulse_tangent hη (hη.trans_le hx) (hη.trans_le hy) K
  obtain ⟨hl, hu⟩ := slope_bounds hη hK hx hx'
  calc
    _ ≤ slope η K x * (y - x) := by linarith only [ht, sq_nonneg (√y - √x)]
    _ ≤ slope η K x * |y - x| := mul_le_mul_of_nonneg_left (le_abs_self _) hl
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (abs_nonneg _)

lemma pulse_lipschitz (hη : 0 < η) (hK : 0 ≤ K)
    (hx : η ≤ x) (hx' : x ≤ K + η) (hy : η ≤ y) (hy' : y ≤ K + η) :
    |pulse η K y - pulse η K x| ≤ 2 * width η K * |y - x| := by
  have h := pulse_diff_le hη hK hy hy' hx
  rw [abs_sub_comm x y] at h
  exact abs_le.mpr ⟨by linarith only [h], pulse_diff_le hη hK hx hx' hy⟩

private lemma young_root (hx : 0 ≤ x) (hy : 0 ≤ y) (a b c : ℝ) :
    2 * (2 * a * |y - x| * (b * c)) ≤
      (√y - √x) ^ 2 * b ^ 2 + 8 * a ^ 2 * c ^ 2 * (x + y) := by
  have hd : |y - x| = |√y - √x| * (√y + √x) := by
    calc
      _ = |(√y - √x) * (√y + √x)| := by
        rw [mul_comm (√y - √x), ← sq_sub_sq, sq_sqrt hy, sq_sqrt hx]
      _ = _ := by rw [abs_mul, abs_of_nonneg (add_nonneg (sqrt_nonneg y) (sqrt_nonneg x))]
  have hs : (√y + √x) ^ 2 ≤ 2 * (x + y) := by
    linarith only [sq_nonneg (√y - √x), sq_sqrt hy, sq_sqrt hx]
  have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * a ^ 2 * c ^ 2 by positivity)
  have h := sq_nonneg (|√y - √x| * b - 2 * a * (√y + √x) * c)
  rw [sub_sq, mul_pow |√y - √x| b, sq_abs] at h
  rw [hd]
  linarith only [h, ht]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma pulse_cross (hη : 0 < η) (hK : 0 ≤ K)
    (hx : η ≤ x) (hx' : x ≤ K + η) (hy : η ≤ y) (hy' : y ≤ K + η)
    (u v : E) (hv : ‖v‖ ≤ m) :
    2 * ((pulse η K y - pulse η K x) * ⟪u, v⟫_ℝ) ≤
      (√y - √x) ^ 2 * ‖u‖ ^ 2 + 8 * width η K ^ 2 * m ^ 2 * (x + y) := by
  have hw : 0 ≤ width η K := zero_le_one.trans (width_ge_one hη hK)
  have hi := (abs_real_inner_le_norm u v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg u))
  have hc := mul_le_mul (pulse_lipschitz hη hK hx hx' hy hy') hi
    (abs_nonneg _) (show 0 ≤ 2 * width η K * |y - x| by positivity)
  rw [← abs_mul] at hc
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (young_root (hη.le.trans hx) (hη.le.trans hy) (width η K) ‖u‖ m)

private lemma pulse_step (hη : 0 < η) (hK : 0 ≤ K)
    (hx : η ≤ x) (hx' : x ≤ K + η) (hy : η ≤ y) (hy' : y ≤ K + η)
    (u v : E) (hv : ‖v‖ ≤ m) :
    pulse η K y * ‖u + v‖ ^ 2 ≤
      pulse η K x * ‖u‖ ^ 2 + slope η K x * ‖u‖ ^ 2 * (y - x)
      + 2 * pulse η K x * ⟪u, v⟫_ℝ
      + 8 * width η K ^ 2 * m ^ 2 * (x + y) + 2 * width η K * m ^ 2 * y := by
  have hw : 0 ≤ width η K := zero_le_one.trans (width_ge_one hη hK)
  have hy0 := hη.le.trans hy
  have ht := mul_le_mul_of_nonneg_right
    (pulse_tangent hη (hη.trans_le hx) (hη.trans_le hy) K) (sq_nonneg ‖u‖)
  have hc := pulse_cross hη hK hx hx' hy hy' u v hv
  have hb := mul_le_mul (pulse_bounds hη hy hy').2
    (pow_le_pow_left₀ (norm_nonneg v) hv 2) (sq_nonneg ‖v‖)
    (show 0 ≤ 2 * width η K * y by positivity)
  rw [norm_add_sq_real]
  linarith only [ht, hc, hb]

/-- One raw conditional row. No lower bound on any slot probability is used. -/
theorem conditional_row {ι : Type*} [Fintype ι]
    (hη : 0 < η) (hK : 0 ≤ K) (hx : η ≤ x) (hx' : x ≤ K + η)
    (p y : ι → ℝ) (u : E) (v : ι → E)
    (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (hy : ∀ i, η ≤ y i) (hy' : ∀ i, y i ≤ K + η)
    (hmean : ∑ i, p i * y i = x)
    (hcenter : ∑ i, p i • v i = 0) (hv : ∀ i, ‖v i‖ ≤ m) :
    ∑ i, p i * (weight η K (y i) * ‖u + v i‖ ^ 2) ≤
      weight η K x * ‖u‖ ^ 2 + (2 + 16 * width η K) * x * m ^ 2 := by
  have hw : 0 < width η K := lt_of_lt_of_le zero_lt_one (width_ge_one hη hK)
  have hi : ∑ i, p i * ⟪u, v i⟫_ℝ = 0 := by
    have h := congrArg (fun z : E => ⟪u, z⟫_ℝ) hcenter
    simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using h
  let a := pulse η K x * ‖u‖ ^ 2 - slope η K x * ‖u‖ ^ 2 * x
    + 8 * width η K ^ 2 * m ^ 2 * x
  let b := slope η K x * ‖u‖ ^ 2 + 8 * width η K ^ 2 * m ^ 2 + 2 * width η K * m ^ 2
  let c := 2 * pulse η K x
  have hrow : ∑ i, p i * (pulse η K (y i) * ‖u + v i‖ ^ 2) ≤
      pulse η K x * ‖u‖ ^ 2 + (2 + 16 * width η K) * x * m ^ 2 * width η K := by
    calc
      _ ≤ ∑ i, p i * (a + b * y i + c * ⟪u, v i⟫_ℝ) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
        exact (pulse_step hη hK hx hx' (hy i) (hy' i) u (v i) (hv i)).trans_eq
          (by unfold a b c; ring)
      _ = a * (∑ i, p i) + b * (∑ i, p i * y i) + c * (∑ i, p i * ⟪u, v i⟫_ℝ) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hpsum, hmean, hi]; unfold a b c; ring
  have hcancel : weight η K x * ‖u‖ ^ 2 * width η K = pulse η K x * ‖u‖ ^ 2 := by
    unfold weight
    rw [mul_right_comm, div_mul_cancel₀ _ hw.ne']
  calc
    _ = (∑ i, p i * (pulse η K (y i) * ‖u + v i‖ ^ 2)) / width η K := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun i _ => by unfold weight; ring
    _ ≤ _ := (div_le_iff₀ hw).2 (hrow.trans_eq (by
      rw [add_mul (weight η K x * ‖u‖ ^ 2), hcancel]))

end CriticalCounting.PrefixDensity

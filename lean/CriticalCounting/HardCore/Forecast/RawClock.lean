import CriticalCounting.HardCore.Forecast.RawPulse

/-!
# A raw prefix clock with a linear horizon prefactor

This estimate is for total occupation, not a probability at the final
time. The same raw child map and slot law are used throughout. An
arbitrary adapted score b may increase by at most w at each departure.
The uniform hypothesis concerns only the raw first moment of w.

Integration notes (review). Status: exact, graph-free and sound. Setting: any child map on S with d ≥ 2, w ≥ 0 and τ ≥ 0, a score b with b(child s i) ≤ b(s) + w(s) for every s and i, and the uniform raw first moment 4τ·raw_n(w)(s) ≤ 1 for EVERY n and s, not only at the root. Then raw_exp_clock gives raw_n(e^{τb})(s) ≤ e^{τb(s)}·n·(1+4τ raw_n w(s)), and raw_clock_tail gives raw_n(1[b > T])(s) ≤ 2n·e^{−τ(T−b(s))}. The inequality b ≤ T is tested, so ties are not missed. Since raw_n of any [0,1] field is ≤ n, the tail is informative only for τ(T−b(s)) > log 2. It is useful as the ε of RawPulse.raw_column only when τ(T−b(s)) ≳ log(2n·m·crude(m,k,α)). Closes: the generic additive-score cutoff tail on an unnormalised raw tree, with a linear horizon factor. Does not supply w or τ, or verify the first-moment hypothesis on the physical tree (see SlotGeometry.raw_missed). No cost model. raw_const_factor duplicates RawPulse.raw_scale (both private). Contributed through the Dot handoff resumed-forecast-20261213/hc-slot-geometry.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-slot-geometry, file RawClock.lean (sha256 07b2d3c6...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse

open RawRowTrial AngularLoss Real
open scoped Classical

private lemma exp_small_incr {x : ℝ} (hx : 0 ≤ x) (h : 4 * x ≤ 1) :
    exp x ≤ 1 + 2 * x := by
  have ha := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add, neg_add_cancel, exp_zero] at ha
  by_contra! hbad
  have hb := mul_lt_mul_of_pos_right hbad (show 0 < 1 - x by linarith)
  have hc := mul_nonneg hx (show 0 ≤ 1 - 2*x by linarith)
  nlinarith only [ha, hb, hc]

variable {S : Type*} {d : ℕ} (child : S → Fin d → S)
  {w b : S → ℝ} {τ : ℝ}

private lemma mgf_step (hw : ∀ s, 0 ≤ w s) (hτ : 0 ≤ τ)
    (hR : ∀ n s, 4 * τ * raw child w n s ≤ 1)
    (hinc : ∀ s i, b (child s i) ≤ b s + w s)
    (n : ℕ) (s : S) (i : Fin d) :
    exp (τ * b (child s i)) * n * (1 + 4 * τ * raw child w n (child s i)) ≤
      exp (τ * b s) * n * ((1 + 4 * τ * w s) + 4 * τ * raw child w n (child s i)) := by
  have hw' : 4 * (τ * w s) ≤ 1 := by
    simpa [raw, slotAvg, mul_assoc] using hR 1 s
  have he : exp (τ * b (child s i)) ≤ exp (τ * b s) * (1 + 2 * (τ * w s)) := by
    refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hinc s i) hτ)).trans ?_
    rw [mul_add, exp_add]
    exact mul_le_mul_of_nonneg_left (exp_small_incr (mul_nonneg hτ (hw s)) hw') (exp_pos _).le
  have hm := mul_le_mul_of_nonneg_left
    (hR n (child s i)) (show 0 ≤ 2 * (τ * w s) from mul_nonneg (by norm_num) (mul_nonneg hτ (hw s)))
  have hr := raw_nonneg child hw n (child s i)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n))
    (by positivity : 0 ≤ 1 + 4 * τ * raw child w n (child s i))).trans ?_
  rw [show exp (τ * b s) * (1 + 2 * (τ * w s)) * n =
    exp (τ * b s) * n * (1 + 2 * (τ * w s)) by ring, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hm]

/-- Raw occupation moment. The sufficient first-moment bound is
uniform over every possible restart, not merely the initial state. -/
theorem raw_exp_clock (hd : 2 ≤ d) (hw : ∀ s, 0 ≤ w s) (hτ : 0 ≤ τ)
    (hR : ∀ n s, 4 * τ * raw child w n s ≤ 1)
    (hinc : ∀ s i, b (child s i) ≤ b s + w s) (n : ℕ) (s : S) :
    raw child (fun t => exp (τ * b t)) n s ≤
      exp (τ * b s) * n * (1 + 4 * τ * raw child w n s) := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih =>
    rw [raw]
    refine (add_le_add le_rfl (slotAvg_mono (w := fun i =>
      exp (τ * b s) * n * ((1 + 4 * τ * w s) + 4 * τ * raw child w n (child s i)))
      (fun i => (ih _).trans (mgf_step child hw hτ hR hinc n s i)))).trans ?_
    rw [slotAvg_mul, slotAvg_add, slotAvg_const hd, slotAvg_mul, Nat.cast_succ]
    have hpos := mul_nonneg (mul_nonneg (exp_pos (τ * b s)).le
      (show 0 ≤ 4 * τ by positivity)) (raw_nonneg child hw (n+1) s)
    rw [raw] at hpos ⊢
    linarith only [hpos]

private lemma raw_const_factor (r : ℝ) (f : S → ℝ) (n : ℕ) (s : S) :
    raw child (fun t => r * f t) n s = r * raw child f n s := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih => simp only [raw, ih, slotAvg_mul, mul_add]

/-- Raw omitted mass is a sum over prefix lengths 0,...,n−1; the
prefactor is two times n, not two to the power n. A tie is retained. -/
theorem raw_clock_tail (hd : 2 ≤ d) (hw : ∀ s, 0 ≤ w s) (hτ : 0 ≤ τ)
    (hR : ∀ n s, 4 * τ * raw child w n s ≤ 1)
    (hinc : ∀ s i, b (child s i) ≤ b s + w s) (T : ℝ) (n : ℕ) (s : S) :
    raw child (missed (fun t => decide (b t ≤ T))) n s ≤
      2 * (n : ℝ) * exp (-(τ * (T - b s))) := by
  have hl (t : S) : missed (fun t => decide (b t ≤ T)) t ≤
      exp (-(τ * T)) * exp (τ * b t) := by
    unfold missed
    split
    · positivity
    · rename_i h
      have hbt : T ≤ b t := le_of_not_ge fun he => h (decide_eq_true he)
      rw [← exp_add, one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hbt hτ]
  refine (raw_mono child hl n s).trans ?_
  rw [raw_const_factor]
  refine (mul_le_mul_of_nonneg_left (raw_exp_clock child hd hw hτ hR hinc n s)
    (exp_pos _).le).trans ?_
  have h2 : 1 + 4 * τ * raw child w n s ≤ 2 := by linarith only [hR n s]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
    (show 0 ≤ exp (τ * b s) * n by positivity)) (exp_pos _).le).trans ?_
  rw [show -(τ * (T - b s)) = -(τ * T) + τ * b s by ring, exp_add]
  exact le_of_eq (by ring)

end CriticalCounting.ForecastSwap.LiftedPulse

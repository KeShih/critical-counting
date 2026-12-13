import CriticalCounting.HardCore.Forecast.RawClock

/-!
# A finite fixed-horizon exponential tilt

The clock in RawClock bounds all omitted rows by a sum over layers.
Here we instead evaluate a single length-n nominal path and accumulate
a nonnegative charge at every departure. This removes the n factor
from the high-score tail needed for the coarse-ticket discard.

Integration notes (review). Status: exact, graph-free and sound. fuel n s u = exp(τ·Σ_{t<n} f(s_t)) along the slot string u from s, charged at the n departure states. fuel_bound (d ≥ 2, f ≥ 0, τ ≥ 0 and the uniform raw first moment 4τ·raw_m f(z) ≤ 1 for every m and z) gives E_{u uniform on Fin d^n}[fuel n s u] ≤ 1 + 4τ·raw_n f(s) ≤ 2. This is the exponential moment of the total charge of one length-n path, with no horizon factor. It is a linearised Khas'minskii lemma. Summing it over prefix lengths recovers RawClock.raw_exp_clock, so it is the stronger statement. Only horizons ≤ n are used: by raw_step, the hypothesis ∀ z, 4τ·raw_n f z ≤ 1 at the fixed n would suffice. Also 1 ≤ d would suffice. The RawClock import supplies nothing beyond the namespace (exp_small_incr is re-proved inline). NOT stated: any tail. Markov plus monotonicity of the cumulative sum would give the single-path bound P(b(s)+Σ_{t<n} f(s_t) > T) ≤ 2e^{-τ(T−b(s))}, but this is not written. The module does NOT remove the factor n from raw_clock_tail/SlotGeometry.raw_missed: these bound raw occupation (the ε of RawPulse.raw_column), for which n is intrinsic. Intended consumer: RejectedTags.nominalHigh (the bare-run tail item). Still open there: the instantiation (S = NState with nomMove via Seeds.word_nomPath_law/pexp_nomDecode_eq_words, or Slot P/step P with a link to nomSeedLaw); the deterministic bound Σ_j charge_w(A_j) ≤ Σ_turns charge_w(N[pivot]) on live histories; and the hypothesis hr itself (ScoreMoment's first moment with w = Bsc_k/M; SlotGeometry's hclock is not exported). nominalHigh is therefore still unbounded. No cost model. README needs an E row. Contributed through the Dot handoff resumed-forecast-20261213/hc-fixed-tilt (source identical to the packet).

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-fixed-tilt (sha256 5ef5f747...); rechecked here.

Update (integration, 2026-12-13): `fuel_bound` is instantiated on the nominal law in `NominalPayment.nominalHigh_le` (via raw_collect and the word identity at horizon t).
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse
open Finset RawRowTrial AngularLoss Real

variable {S : Type*} {d : ℕ} (child : S → Fin d → S) (f : S → ℝ) (τ : ℝ)

def fuel : (n : ℕ) → S → (Fin n → Fin d) → ℝ
  | 0, _, _ => 1
  | n+1, s, u => exp (τ * f s) * fuel n (child s (u 0)) (Fin.tail u)

theorem fuel_nonneg (n : ℕ) (s : S) (u : Fin n → Fin d) :
    0 ≤ fuel child f τ n s u := by
  induction n generalizing s with
  | zero => simp [fuel]
  | succ n ih => rw [fuel]; exact mul_nonneg (exp_pos _).le (ih _ _)

private lemma fuel_unfold (n : ℕ) (s : S) :
    (∑ u : Fin (n+1) → Fin d, ((d:ℝ)⁻¹)^(n+1) * fuel child f τ (n+1) s u) =
    exp (τ * f s) * slotAvg (fun i => ∑ v : Fin n → Fin d,
      ((d:ℝ)⁻¹)^n * fuel child f τ n (child s i) v) := by
  let e : (Fin d × (Fin n → Fin d)) ≃ (Fin (n+1) → Fin d) :=
    Fin.consEquiv (fun _ : Fin (n+1) => Fin d)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  unfold slotAvg
  rw [div_eq_mul_inv]
  simp only [sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
  have hv : Fin.tail (e (i,v)) = v := by
    funext j
    change e (i,v) j.succ = v j
    simp only [e, Fin.consEquiv_apply, Fin.cons_succ]
  rw [fuel, hv]
  simp only [e, Fin.consEquiv_apply, Fin.cons_zero, pow_succ]
  ring

private lemma clock_supersolution (hd : 2 ≤ d) (hf : ∀ s, 0 ≤ f s) (hτ : 0 ≤ τ)
    (hr : ∀ n s, 4 * τ * raw child f n s ≤ 1) (n : ℕ) (s : S) :
    exp (τ * f s) * slotAvg (fun i => 1 + 4 * τ * raw child f n (child s i)) ≤
      1 + 4 * τ * raw child f (n+1) s := by
  have hx := mul_nonneg hτ (hf s)
  have h1 : 4 * (τ * f s) ≤ 1 := by simpa [raw, slotAvg, mul_assoc] using hr 1 s
  have he : exp (τ * f s) ≤ 1 + 2 * (τ * f s) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(τ*f s))) (exp_pos (τ*f s)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    by_contra! hbad
    have hb := mul_lt_mul_of_pos_right hbad (show 0 < 1 - τ*f s by linarith)
    have hc := mul_nonneg hx (show 0 ≤ 1 - 2*(τ*f s) by linarith)
    nlinarith only [h, hb, hc]
  have hA : 0 ≤ slotAvg (fun i => 1 + 4 * τ * raw child f n (child s i)) :=
    div_nonneg (sum_nonneg fun i _ => add_nonneg zero_le_one
      (mul_nonneg (by positivity) (raw_nonneg child hf _ _))) (Nat.cast_nonneg _)
  have hB := slotAvg_le_const hd (fun i => 1 + 4 * τ * raw child f n (child s i))
    (r := 2) (fun i => by linarith only [hr n (child s i)])
  have hpay := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * (τ * f s) by positivity)
  refine (mul_le_mul_of_nonneg_right he hA).trans ?_
  rw [add_mul, one_mul]
  refine (add_le_add le_rfl hpay).trans_eq ?_
  rw [slotAvg_add, slotAvg_const hd, slotAvg_mul, raw]
  ring

theorem fuel_bound (hd : 2 ≤ d) (hf : ∀ s, 0 ≤ f s) (hτ : 0 ≤ τ)
    (hr : ∀ n s, 4 * τ * raw child f n s ≤ 1) (n : ℕ) (s : S) :
    (∑ u : Fin n → Fin d, ((d:ℝ)⁻¹)^n * fuel child f τ n s u) ≤
      1 + 4 * τ * raw child f n s := by
  induction n generalizing s with
  | zero => simp [raw, fuel]
  | succ n ih =>
    rw [fuel_unfold]
    exact (mul_le_mul_of_nonneg_left (slotAvg_mono fun i => ih (child s i))
      (exp_pos _).le).trans (clock_supersolution child f τ hd hf hτ hr n s)

end CriticalCounting.ForecastSwap.LiftedPulse

import CriticalCounting.HardCore.Forecast.Recorder
import CriticalCounting.HardCore.Forecast.RealDrift
import CriticalCounting.HardCore.Forecast.Motion

/-!
# The RealDefect → Motion bridge on the Recorder tape (App. D.2/D.3, step 7 input)

Paper (App. D.3, "Lifted drift", lines 1278–1281 of the text extraction):

> For either similarity and a fixed vector u, set Z_t = (−1)^t (Ψ(Ŷ¹_t) − Ψ(Ŷ⁰_t)) u.
> Up to any stop σ before a forced departure (different masks), exactly Z = E_i a#_i Z_i.

and the real backward (T1) lines of App. D.2 (loss, drift) which `RealDefect`/`RealDrift`
prove for one pair of actual child profiles.

This file writes the instance of `RawRowTrial.Motion.Local` on the actual state space
`Comparison.Tape P` of `Recorder.lean` (child map `advance P T w`, i.e. the uncut nominal
slot tree `step P` with an additive clock), which the integration notes of `Motion`,
`RealDefect`, `RealDrift` and `Recorder` record as open ("no declaration defines z, C, D
on Tape P or proves `Motion.Local (advance P T w) z C D (2*centDen d)`").

* `tapeZ T H K U s = orientation(s) · (atRow K (readSlot s) U − atRow H (readSlot s) U)`:
  the signed difference of the two charts with fixed priors `H`, `K` and the common latent
  erasure `U`, read at the current (or, after the clock crossing, frozen) slot.
* `tapeC`, `tapeD`: on an active tape (clock ≤ T) the damping `RealPair.damp` and the bill
  `RealPair.bill` of the two actual child profiles `tuple P H U view`, `tuple P K U view`
  with the actual gates `allowed P H U view`, `allowed P K U view`; after the crossing
  `C = 1`, `D = 0` (a stop, as in the Motion docstring).

Main results.
* `tape_local : Motion.Local (advance P T w) (tapeZ ..) (tapeC ..) (tapeD ..) (2 * centDen d)`
  for every `d ≥ 2`, every pair of priors, every common latent set and every clock.
* `tape_motion`: the resulting bound `E(z_n − z_0)² ≤ (4 + 16 centDen d) · raw(bill)`, with
  `raw` the unconditional raw sum over the first `n` layers of the tape.
* `tape_bill_active`: the bill of an active row unfolds to
  `E_i δ_i² − q² + 8·1[gates differ]` (the loss field of `Local` with equality up to the
  mismatch charge).

Deviations / scope. Real, unlifted, scalar, identity chart (no Ψ-calibration, no lift):
this is the real p = 2 scalar case of the D.2/D.3 drift, not (U8)–(U11). The two charts are
arbitrary priors `H`, `K` (the D.3 use is `K = insert v H`); nothing is assumed about the
gates, and a gate mismatch is paid by `bill` (charge 8), exactly as `RealDrift`.

Review note (adversarial referee, 2026-12-13: accept). `tape_local` is an unconditional
`Motion.Local` instance on the Recorder tape (the gap recorded as open in RealDrift), and
`tape_motion` needs only `d ≥ 2`. This is the real, unlifted scalar recursion, not (U8)–(U11).
As RealDrift notes, `bill` telescopes exactly, so `tape_motion` is informative only where the
square grows little.
-/

noncomputable section
open Finset

namespace CriticalCounting.HardCore.D3

open CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
  CriticalCounting.ForecastSwap.LiftedPulse CriticalCounting.ForecastSwap.LiftedPulse.Comparison
  CriticalCounting.RawRowTrial

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

/-- Signed chart difference read on the tape. -/
def tapeZ (T : ℝ) (H K U : Finset V) (s : Tape P) : ℝ :=
  orientation P s * (atRow P K (readSlot P T s) U - atRow P H (readSlot P T s) U)

/-- Damping: the actual mean secant at an active common-live row, `0` at any other
active row, `1` after the crossing (frozen). -/
def tapeC (T : ℝ) (H K U : Finset V) (s : Tape P) : ℝ :=
  if s.clock ≤ T then
    damp (tuple P H U s.view) (tuple P K U s.view) (allowed P H U s.view) (allowed P K U s.view)
  else 1

/-- Defect bill of the active row (`RealPair.bill`, mismatch charge 8), `0` after the
crossing. -/
def tapeD (T : ℝ) (H K U : Finset V) (s : Tape P) : ℝ :=
  if s.clock ≤ T then
    bill (tuple P H U s.view) (tuple P K U s.view) (allowed P H U s.view) (allowed P K U s.view)
  else 0

variable {P}

/-- At an active row the parent value is the signed gated move. -/
theorem tapeZ_active (hd : 2 ≤ d) (T : ℝ) (H K U : Finset V) (s : Tape P) (h : s.clock ≤ T) :
    tapeZ P T H K U s = orientation P s *
      qMove (tuple P H U s.view) (tuple P K U s.view)
        (allowed P H U s.view) (allowed P K U s.view) := by
  unfold tapeZ qMove
  rw [show readSlot P T s = s.view by simp [readSlot, h], active_value P hd H U s.view,
    active_value P hd K U s.view]

/-- At an active row the d children carry minus the parent orientation times the child
increments. -/
theorem tapeZ_child (T : ℝ) (w : Slot P → ℝ) (H K U : Finset V) (s : Tape P)
    (h : s.clock ≤ T) (j : Fin d) :
    tapeZ P T H K U (advance P T w s j) =
      -(orientation P s * diff (tuple P H U s.view) (tuple P K U s.view) j) := by
  obtain ⟨h1, h2⟩ := active_next P T w s j h
  unfold tapeZ
  rw [h1, h2]
  simp only [diff, tuple]
  ring

/-- After the crossing the children repeat the frozen value. -/
theorem tapeZ_stopped (T : ℝ) (w : Slot P → ℝ) (H K U : Finset V) (s : Tape P)
    (h : ¬ s.clock ≤ T) (j : Fin d) :
    tapeZ P T H K U (advance P T w s j) = tapeZ P T H K U s := by
  obtain ⟨_, h2, h3⟩ := stopped_next P T w s j h
  unfold tapeZ
  rw [h2, h3]

/-- Loss field at an active row, unfolded. -/
theorem tape_bill_active (T : ℝ) (H K U : Finset V) (s : Tape P) (h : s.clock ≤ T) :
    tapeD P T H K U s =
      ms (diff (tuple P H U s.view) (tuple P K U s.view)) -
        qMove (tuple P H U s.view) (tuple P K U s.view)
          (allowed P H U s.view) (allowed P K U s.view) ^ 2 +
        (if allowed P H U s.view = allowed P K U s.view then 0 else 8) := by
  unfold tapeD
  rw [if_pos h, bill_unfold]

/-- **The RealDefect → Motion bridge.** The actual tape, with the actual two-chart
difference, is a `Motion.Local` process with `K = 2·centDen d`. -/
theorem tape_local (hd : 2 ≤ d) (T : ℝ) (w : Slot P → ℝ) (H K U : Finset V) :
    Motion.Local (advance P T w) (tapeZ P T H K U) (tapeC P T H K U) (tapeD P T H K U)
      (2 * centDen d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    unfold tapeD
    split
    · exact bill_nonneg hd _ _ _ _
    · exact le_rfl
  · intro s
    unfold tapeC
    split
    · exact damp_mem hd (tuple_box P hd H U s.view) (tuple_box P hd K U s.view) _ _
    · exact ⟨zero_le_one, le_rfl⟩
  · intro s
    by_cases h : s.clock ≤ T
    · set x := tuple P H U s.view
      set y := tuple P K U s.view
      have hc : (fun i => tapeZ P T H K U (advance P T w s i) ^ 2) =
          fun i => diff x y i ^ 2 := by
        funext i
        rw [tapeZ_child T w H K U s h i, neg_sq, mul_pow, orientation_sq, one_mul]
      rw [hc, tapeZ_active hd T H K U s h, mul_pow, orientation_sq, one_mul,
        tape_bill_active T H K U s h]
      change ms (diff x y) - _ ≤ _
      have : (0:ℝ) ≤ if allowed P H U s.view = allowed P K U s.view then 0 else 8 := by
        split <;> norm_num
      linarith
    · have hc : (fun i => tapeZ P T H K U (advance P T w s i) ^ 2) =
          fun _ => tapeZ P T H K U s ^ 2 := by
        funext i
        rw [tapeZ_stopped T w H K U s h i]
      rw [hc, slotAvg_const hd]
      simp [tapeD, h]
  · intro s
    by_cases h : s.clock ≤ T
    · set x := tuple P H U s.view
      set y := tuple P K U s.view
      set l := allowed P H U s.view
      set r := allowed P K U s.view
      have hc : slotAvg (fun i => tapeZ P T H K U (advance P T w s i)) =
          -(orientation P s * slotAvg (diff x y)) := by
        have he : (fun i => tapeZ P T H K U (advance P T w s i)) =
            fun i => (-orientation P s) * diff x y i := by
          funext i
          rw [tapeZ_child T w H K U s h i]
          ring
        rw [he, slotAvg_mul]
        ring
      have hC : tapeC P T H K U s = damp x y l r := by simp [tapeC, h, x, y, l, r]
      have hD : tapeD P T H K U s = bill x y l r := by simp [tapeD, h, x, y, l, r]
      rw [hc, hC, hD, tapeZ_active hd T H K U s h]
      have he : (orientation P s * qMove x y l r - damp x y l r *
          -(orientation P s * slotAvg (diff x y))) ^ 2 =
          orientation P s ^ 2 * (qMove x y l r + damp x y l r * slotAvg (diff x y)) ^ 2 := by
        ring
      rw [he, orientation_sq, one_mul]
      exact actual_drift hd (tuple_box P hd H U s.view) (tuple_box P hd K U s.view) l r
    · have hc : (fun i => tapeZ P T H K U (advance P T w s i)) =
          fun _ => tapeZ P T H K U s := by
        funext i
        rw [tapeZ_stopped T w H K U s h i]
      rw [hc, slotAvg_const hd]
      simp [tapeC, tapeD, h]

/-- Squared motion of the actual two-chart difference along the raw tape, with no
time-length loss: `E (z_n − z_0)² ≤ (4 + 16·centDen d) · Σ_{t<n} E bill_t`. -/
theorem tape_motion (hd : 2 ≤ d) (T : ℝ) (w : Slot P → ℝ) (H K U : Finset V) (n : ℕ)
    (s : Tape P) :
    Motion.level (advance P T w) (fun t => (tapeZ P T H K U t - tapeZ P T H K U s) ^ 2) n s ≤
      (4 + 8 * (2 * centDen d)) * raw (advance P T w) (tapeD P T H K U) n s :=
  Motion.squared_motion (advance P T w) (tapeZ P T H K U) (tapeC P T H K U)
    (tapeD P T H K U) hd (by linarith [centDen_ge hd]) (tape_local hd T w H K U) n s

end CriticalCounting.HardCore.D3

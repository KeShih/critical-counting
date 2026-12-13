import CriticalCounting.HardCore.Forecast.CalibratedChord
import CriticalCounting.HardCore.Forecast.RawPulse
import CriticalCounting.HardCore.Forecast.SlotPath

/-!
# The fixed-chart comparison record

The nominal view always takes the physical child step. The record
reads that view until the strict overshoot, then retains the child
at which the overshoot first happened, preserving its sign as well.
No assumption is made on the angle at such an end.

Integration notes (review). Scope: a deterministic, real, unlifted record on the physical nominal slot tree `step P`, the same child map as RawPulse, SlotPath and AllStart. A `Tape` has a nominal view, a held slot, an additive clock (weights w ≥ 0 per departing slot) and a parity. While clock ≤ T, equality included, `advance` reads the nominal child, holds it, adds w(view) and flips the sign. The child whose arrival takes the clock above T is still read, with the flipped sign (`crossing`, `active_next`); afterwards the read slot, sign and clock are frozen (`stopped_next`). The held value is the true field and need not be 0. `rank` is |S| on live slots and 0 at the cemetery, and strictly decreases on live departures (`rank_drop`, `rank_card`); the statement that the view is dead after |V| steps is not written. `active_value`: atRow P H t U = gated (pivot ∉ H∪U) (atRow on the d nominal children). Erasures never change `step`, and hypothetical child values below an erased pivot are retained (paper App. D.2, 'Exact factors'). `gate_cover`: if H, K agree off A, then 8·1[gates differ] ≤ 8·collect(1_A); the 8 matches `RealPair.bill`. Closes: the per-state ingredients of the physical state construction in the RealDefect → Motion.Local bridge. On S = Tape P with child = advance P T w, z = orientation·(atRow K (readSlot T ·) U − atRow H (readSlot T ·) U), C = damp or 1, D = bill or 0, every Local field reduces to RealDrift and to this file. That instance is not written, so the bridge stays open until it is. Not covered: a clock tail or (G2) allowance, artificial-end costs, the D.2 crossing rule G(x,N_I) ≥ a (this tape stops one row after the triggering departure; the name `crossing` means clock > T, not the D.2 crossing of PhysicalCrossing or StageCount), the composite of gate_cover with SlotPath.raw_collect, stages, K* sharing, (A1), (A4)/(A4e), (H1)/(H1b), lifts, and RawPulse's inputs (i)–(iv). The namespace LiftedPulse.Comparison is historical; nothing here is lifted. D.2 is not proved.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-recorder (sha256 97db5e0b...; lint fixes: three omit lines, one unused binder); rechecked here.
-/

noncomputable section
open Finset

namespace CriticalCounting.ForecastSwap.LiftedPulse.Comparison
open AngularLoss Chord

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}

structure Tape (P : PortNumbering G d) where
  view : Slot P
  held : Slot P
  clock : ℝ
  odd : Bool

variable (P : PortNumbering G d)

def origin (t : Slot P) (b : ℝ) : Tape P := ⟨t,t,b,false⟩

def orientation (s : Tape P) : ℝ := if s.odd then -1 else 1

def readSlot (T : ℝ) (s : Tape P) : Slot P :=
  if s.clock ≤ T then s.view else s.held

def advance (T : ℝ) (w : Slot P → ℝ) (s : Tape P) (j : Fin d) : Tape P :=
  let u := step P s.view j
  if s.clock ≤ T then ⟨u,u,s.clock + w s.view,!s.odd⟩
  else ⟨u,s.held,s.clock,s.odd⟩

omit [DecidableEq V] in
omit [Fintype V] [DecidableRel G.Adj] in
theorem orientation_sq (s : Tape P) : orientation P s ^ 2 = 1 := by
  unfold orientation; split <;> norm_num

theorem view_next (T : ℝ) (w : Slot P → ℝ) (s : Tape P) (j : Fin d) :
    (advance P T w s j).view = step P s.view j := by
  by_cases h : s.clock ≤ T <;> simp [advance,h]

theorem clock_step (T : ℝ) (w : Slot P → ℝ) (hw : ∀ t, 0 ≤ w t)
    (s : Tape P) (j : Fin d) :
    s.clock ≤ (advance P T w s j).clock ∧
    (advance P T w s j).clock ≤ s.clock + w s.view := by
  by_cases h : s.clock ≤ T <;> simp [advance,h,hw s.view]

/-- Covers the first crossing even when the parent is exactly on T. -/
theorem active_next (T : ℝ) (w : Slot P → ℝ) (s : Tape P) (j : Fin d)
    (h : s.clock ≤ T) :
    readSlot P T (advance P T w s j) = step P s.view j ∧
    orientation P (advance P T w s j) = -orientation P s := by
  constructor
  · simp [readSlot,advance,h]
  · cases he : s.odd <;> norm_num [orientation,advance,h,he]

theorem crossing (T : ℝ) (w : Slot P → ℝ) (s : Tape P) (j : Fin d)
    (h : s.clock ≤ T) (ho : T < s.clock + w s.view) :
    T < (advance P T w s j).clock ∧
    (advance P T w s j).held = step P s.view j ∧
    readSlot P T (advance P T w s j) = step P s.view j ∧
    orientation P (advance P T w s j) = -orientation P s := by
  refine ⟨?_,?_,active_next P T w s j h⟩
  · simpa only [advance,if_pos h] using ho
  · simp [advance,h]

theorem stopped_next (T : ℝ) (w : Slot P → ℝ) (s : Tape P) (j : Fin d)
    (h : ¬s.clock ≤ T) :
    (advance P T w s j).clock = s.clock ∧
    readSlot P T (advance P T w s j) = readSlot P T s ∧
    orientation P (advance P T w s j) = orientation P s := by
  simp [readSlot,orientation,advance,h]

/-- Directed rank decreases on living rows. A nominal dead child has
rank zero, and no deletion chart can revive it. -/
def rank (t : Slot P) : ℕ := (t.val.map fun a => a.S.card).getD 0

omit [DecidableEq V] in
omit [DecidableRel G.Adj] in
theorem rank_card (t : Slot P) : rank P t ≤ Fintype.card V := by
  cases ht : t.val with
  | none => simp [rank,ht]
  | some a => simpa [rank,ht] using card_le_univ a.S

omit [DecidableEq V] in
omit [Fintype V] [DecidableRel G.Adj] in
theorem rank_zero (t : Slot P) : rank P t = 0 ↔ t.val = none := by
  cases ht : t.val with
  | none => simp [rank,ht]
  | some a =>
    have hn := card_pos.mpr (show a.S.Nonempty from ⟨a.x,(t.property a ht).1⟩)
    have hs : rank P t = a.S.card := by simp [rank,ht]
    constructor
    · intro hx
      exact (hn.ne' (hs.symm.trans hx)).elim
    · intro h; cases h

theorem rank_drop (t : Slot P) (j : Fin d) (ht : t.val ≠ none) :
    rank P (step P t j) < rank P t := by
  cases h : t.val with
  | none => exact (ht h).elim
  | some a =>
    have hg := t.property a h
    cases he : P.child a j with
    | none =>
      have hn := card_pos.mpr (show a.S.Nonempty from ⟨a.x,hg.1⟩)
      simpa [rank, step, h, he] using hn
    | some b => simpa [rank, step, h, he] using P.child_card_lt hg he

/-- Directed slot with two fixed erasure sets, one of them the common
latent erasure draw U. No coordinate-specific update of the view. -/
def allowed (H U : Finset V) (t : Slot P) : Bool :=
  match t.val with
  | none => false
  | some s => decide (s.x ∉ H ∪ U)

def tuple (H U : Finset V) (t : Slot P) : Fin d → ℝ :=
  fun i => atRow P H (step P t i) U

theorem tuple_box (hd : 2 ≤ d) (H U : Finset V) (t : Slot P) :
    Box (tuple P H U t) := fun _ => row_mem P H hd _ U

theorem active_value (hd : 2 ≤ d) (H U : Finset V) (t : Slot P) :
    atRow P H t U = gated (allowed P H U t) (tuple P H U t) := by
  unfold atRow
  cases ht : t.val with
  | none => simp [value,gated,allowed,ht]
  | some a =>
    rw [value_eq P (lamC_pos hd).le (t.property a ht)]
    by_cases h : a.x ∈ H ∪ U
    · simp [gated,allowed,ht,alive,h]
    · have ha : allowed P H U t = true := by simp [allowed,ht,h]
      rw [ha, show gated true (tuple P H U t) = angF (lamC d) (tuple P H U t) by rfl,
        outer_sum]
      rw [alive, if_neg h, one_mul]
      simp only [input, tuple, atRow, step, ht, Option.bind_some]

omit [Fintype V] [DecidableRel G.Adj] in
theorem gate_cover (H K U A : Finset V)
    (h : ∀ x, x ∉ A → (x ∈ H ↔ x ∈ K)) (t : Slot P) :
    (if allowed P H U t = allowed P K U t then (0:ℝ) else 8) ≤
      8 * collect P (fun x => if x ∈ A then 1 else 0) t := by
  cases ht : t.val with
  | none => simp [allowed,ht,collect]
  | some a =>
    by_cases ha : a.x ∈ A
    · rw [show collect P (fun x => if x ∈ A then 1 else 0) t = 1 by
        simp [collect,ht,ha]]
      split <;> norm_num
    · have he : allowed P H U t = allowed P K U t := by
        simp [allowed,ht,mem_union,h a.x ha]
      simp [he,collect,ht,ha]

end CriticalCounting.ForecastSwap.LiftedPulse.Comparison

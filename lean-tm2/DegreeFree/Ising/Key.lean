import DegreeFree.Ising.Slots
import DegreeFree.LocalControl

/-! A table position stores arrival, cyclic start, and position in the block.
A dummy take restarts at the same arrival. Its child answer is ignored.
Keeping it in the raw process makes the total mass exactly one. -/

namespace CriticalCounting.Threshold.Spin
open Finset Slot
variable {E : Type} {d : ℕ}

abbrev Key (E : Type) (d : ℕ) := Slot E × Fin d × Fin d

def start [NeZero d] (a : Slot E) (i : Fin d) : Key E d := (a,i,0)

def Layout.slot (L : Layout E d) (k : Key E d) := L.scan k.1 k.2.1 k.2.2

def Layout.nextArrival (L : Layout E d) (k : Key E d) : Slot E :=
  match L.slot k with
  | some b => opp b
  | none => k.1

def forward {α : Type} (fallback : α) (v : Key E d → α) (k : Key E d) : α :=
  if h : k.2.2.val + 1 < d then v (k.1,k.2.1,⟨k.2.2.val+1,h⟩) else fallback

variable [NeZero d]

def Layout.restart {α : Type} (L : Layout E d) (v : Key E d → α) (k : Key E d) (i : Fin d) :=
  v (start (L.nextArrival k) i)

abbrev Value (E : Type) (d : ℕ) := Key E d → Finset E → ℝ

noncomputable section
variable [DecidableEq E]

def forwardCost (u : Value E d) (k : Key E d) (S : Finset E) := forward 0 u k S

def Layout.restartCost (L : Layout E d) (u : Value E d) (k : Key E d) (S : Finset E) :=
  average d (fun i => L.restart u k i S)

omit [NeZero d] [DecidableEq E] in
theorem forward_nonneg {u : Value E d} (hu : ∀ k S, 0 ≤ u k S) (k : Key E d) (S : Finset E) :
    0 ≤ forwardCost u k S := by
  unfold forwardCost forward
  split
  · exact hu _ _
  · exact le_rfl

omit [DecidableEq E] in
theorem Layout.restart_nonneg (L : Layout E d) {u : Value E d} (hu : ∀ k S, 0 ≤ u k S)
    (k : Key E d) (S : Finset E) : 0 ≤ L.restartCost u k S :=
  div_nonneg (sum_nonneg fun _ _ => hu _ _) (Nat.cast_nonneg _)

omit [NeZero d] in
theorem blend_nonneg {j : ℕ} (hj : j < d) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    0 ≤ blend d j l r := by
  simpa [blend] using blend_mono hj hl hr

end
end CriticalCounting.Threshold.Spin

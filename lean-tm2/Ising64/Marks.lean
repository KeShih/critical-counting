import Ising64.Units

/-! Read a prefix of a stored scan in order. Each insertion is charged
for a linear search of the earlier marks. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM

variable {E : Type} [DecidableEq E] {d s : ℕ} (L : Layout E d) (a : Slot E) (i : Fin d)

def markAt (j : ℕ) (C : Finset (Slot E)) :=
  if hj : j < d then
    match L.scan a i ⟨j,hj⟩ with
    | none => C
    | some b => insert b C
  else C

def marksM : ℕ → TimeM (Finset (Slot E))
  | 0 => TimeM.charge {a} 2
  | j+1 => do
    let C ← marksM j
    TimeM.charge (markAt L a i j C) (4*C.card+12)

@[simp] theorem marksM_val (j : ℕ) : (marksM L a i j).val = L.marks a i j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [marksM,val_bind,ih,val_charge,Layout.marks]
    rfl

def marksCost (s : ℕ) := 2+unitSize s*(4*slots s+12)

theorem marksM_time [Fintype E] (f : Limits (Fintype.card E) d s) (j : Fin d) :
    (marksM L a i j.val).time ≤ marksCost s := by
  have h (k) : (marksM L a i k).time ≤ 2+k*(4*slots s+12) := by
    induction k with
    | zero => simp [marksM]
    | succ k ih =>
      have hc := (card_le_univ (marksM L a i k).val).trans (slots_le f)
      rw [marksM,time_bind,time_charge,Nat.succ_mul k]
      omega
  exact (h _).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (j.isLt.le.trans f.block)) _)

#print axioms marksM_val
#print axioms marksM_time
end CriticalCounting.Threshold.Spin.Fast.Meter

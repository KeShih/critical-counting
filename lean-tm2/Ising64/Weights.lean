import Ising64.Center
import Ising64.Grid

/-! Rational operations on mixture weights. No copies of the
underlying signed lists are needed. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {A : Type} {n z D : ℕ} {m : Mix A} {a : ℚ}

def massM (m : Mix A) : TimeM ℚ := sumL (fun p => TimeM.charge p.1 2) m

@[simp] theorem massM_val (m : Mix A) : (massM m).val = mass m := by
  rw [massM,sumL_val]
  rfl

theorem massM_time (hm : Slice D m) (hn : m.length ≤ n) (hd : D.size ≤ z) :
    (massM m).time ≤ sumCost n 2 z z :=
  sum_time hm.den hn hd hd (fun _ h => hm.entry _ h) (fun _ _ => le_rfl)

def timesM (a : ℚ) (m : Mix A) : TimeM (Mix A) :=
  mapL (fun p => do
    let t ← mulQ a p.1
    TimeM.charge (t,p.2) 3) m

@[simp] theorem timesM_val (a : ℚ) (m : Mix A) : (timesM a m).val = times a m := by
  simp only [timesM,mapL_val,val_bind,mulQ_val,val_charge,times]

def timesCost (n z : ℕ) := n * ((scalar z + 3)+1)+1

theorem timesM_time (ha : sizeQ a ≤ 100*z+100)
    (hw : ∀ p ∈ m, sizeQ p.1 ≤ 100*z+100) (hn : m.length ≤ n) :
    (timesM a m).time ≤ timesCost n z := by
  unfold timesM
  refine (map_time (u := scalar z + 3) ?_).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)
  intro p hp
  exact Nat.add_le_add_right (arithmetic ha (hw p hp)) _

theorem Slice.width (h : Slice D m) (hd : D.size ≤ z) (p) (hp : p ∈ m) :
    sizeQ p.1 ≤ 2*z := (h.entry _ hp).sizeQ_le.trans (by omega)

theorem Slice.total (h : Slice D m) (hd : D.size ≤ z) :
    sizeQ (mass m) ≤ 2*z := h.weight.sizeQ_le.trans (by omega)

theorem Slice.scale_time (ha : sizeQ a ≤ 100*z+100)
    (h : Slice D m) (hd : D.size ≤ z) (hn : m.length ≤ n) :
    (timesM a m).time ≤ timesCost n z :=
  timesM_time ha (fun _ hp => (h.width hd _ hp).trans (by omega)) hn

#print axioms massM_time
#print axioms timesM_time
end CriticalCounting.Threshold.Spin.Fast.Meter

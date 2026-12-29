import Ising64.Across
import Ising64.Marks
import Ising64.Cycle

/-! Assemble the two branch maps using the stored layout and deck. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {E : Type} [DecidableEq E] {s d : ℕ} [NeZero d]
  (L : Layout E d) (t : E → ℚ) (v : Deck E d) (k : Key E d)

def earlierM : Branch E := fun m => do
  let u ← TimeM.charge (L.slot k,leftChild v k) 12
  passM t k.2.2 u.1 u.2 m

def acrossM : Branch E := fun m => do
  let u ← TimeM.charge (L.slot k,L.nextArrival k) 12
  let l ← poolM (fun i => v (start u.2 i))
  let P ← marksM L k.1 k.2.1 k.2.2.val
  takeM t d k.1 P u.1 l m

omit [NeZero d] in
theorem earlierM_val (m : Mix (Slot E)) :
    (earlierM L t v k m).val = (program L t s).earlier v k m := by
  simp only [earlierM,val_bind,val_charge,passM_val]
  rfl

theorem acrossM_val (m : Mix (Slot E)) :
    (acrossM L t v k m).val = (program L t s).across v k m := by
  simp only [acrossM,val_bind,val_charge,poolM_val,marksM_val,takeM_val]
  rfl

def earlierCost (s : ℕ) := 12 + passCost s
def acrossCost (s : ℕ) := 12 + (poolCost s + (marksCost s + takeCost s))

variable [Fintype E] {t v}
  (f : Limits (Fintype.card E) d s) (ht : Bounded t d) (hr : Rates t s) (hv : Stored s v)
include f ht hr hv

theorem earlier_bound : CycleBound s d (earlierCost s) (earlierM L t v k) := by
  intro m hm
  have hl := hv.left f k
  simp only [earlierM,val_bind,val_charge,passM_val,time_bind,time_charge]
  exact ⟨pass_result ht hr _ _ hl hm,
    Nat.add_le_add le_rfl (passM_time f ht hr _ _ hl hm)⟩

theorem across_bound : CycleBound s d (acrossCost s) (acrossM L t v k) := by
  intro m hm
  let a := L.nextArrival k
  have hp := hv.pool f a
  have hd : (d*breadth s).size ≤ grain s :=
    (size_mul_le _ _).trans ((Nat.add_le_add_right
      (Nat.size_le_size f.block) _).trans (by unfold grain; omega))
  have hl := poolM_time f (hv.at_start a) hd
  simp only [acrossM,val_bind,val_charge,poolM_val,marksM_val,takeM_val,time_bind,time_charge]
  exact ⟨take_result ht hr _ _ _ hp hm,
    Nat.add_le_add le_rfl (Nat.add_le_add hl (Nat.add_le_add
      (marksM_time L _ _ f _) (takeM_time f hr _ _ _ hp hm)))⟩

#print axioms earlier_bound
#print axioms across_bound
end CriticalCounting.Threshold.Spin.Fast.Meter

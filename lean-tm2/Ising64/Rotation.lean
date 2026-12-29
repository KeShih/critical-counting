import Ising64.Degrees
import Ising64.Center

/-! Build an array for every padded cyclic scan. To simplify the
bound, even the filter forming a roster is charged once per key. -/
namespace FPTASBoth.Ising.Explicit
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Fast
open CriticalCounting.Threshold.Spin.Fast.Meter CriticalCounting.Walks.Cost
open FPTASBoth.Ising.Uniform

variable {m d s : ℕ} [NeZero d]

def siteOf (a : Fin m → Row) (b : Slot (Fin m)) :=
  if b.2 then (a b.1).1 else (a b.1).2.1

def lookup (p : Slot (Fin m) → ℕ) (v : List (Slot (Fin m))) (k : Key (Fin m) d) :
    TimeM (Option (Slot (Fin m))) := do
  let r ← filterL (fun b => TimeM.charge (decide (b ≠ k.1 ∧ p b = p k.1)) 9) v
  let i ← TimeM.charge (k.2.2-k.2.1).val 4
  TimeM.charge r[i]? (i+2)

def rotateM (p : Slot (Fin m) → ℕ) (d : ℕ) [NeZero d] : TimeM (Layout (Fin m) d) := do
  let v ← TimeM.charge (allSlots m) (6*m+1)
  let a ← tab (lookup (d := d) p v)
  TimeM.charge ⟨fun b i j => a (b,i,j)⟩ 2

@[simp] theorem rotateM_val (p : Slot (Fin m) → ℕ) :
    (rotateM p d).val = rotating p d := by
  simp only [rotateM,val_bind,val_charge,tab_val,lookup,filterL_val,rotating,roster]

def lookupCost (s : ℕ) := slots s*9+slots s+1+(4+(unitSize s+2))
def rotateCost (s : ℕ) := 6*labels s+1+(tabCost (keys s) (lookupCost s)+2)

omit [NeZero d] in
theorem lookup_time (p : Slot (Fin m) → ℕ) (f : Limits m d s) (k : Key (Fin m) d) :
    (lookup p (allSlots m) k).time ≤ lookupCost s := by
  have hn : (allSlots m).length ≤ slots s := by
    simp only [allSlots,List.length_product,List.length_finRange,List.length_cons,List.length_nil]
    change m*2 ≤ 2*labels s
    rw [mul_comm]; exact Nat.mul_le_mul_left _ f.edges
  have hi := (k.2.2-k.2.1).isLt.le.trans f.block
  simp only [lookup,time_bind,time_charge,val_charge,filterL_time,lookupCost]
  refine Nat.add_le_add ?_ (by omega)
  exact Nat.add_le_add_right (Nat.add_le_add
    ((sum_map_le_mul _ _ 9 (fun _ _ => le_rfl)).trans (Nat.mul_le_mul_right _ hn)) hn) _

theorem rotateM_time (p : Slot (Fin m) → ℕ) (f : Limits m d s) :
    (rotateM p d).time ≤ rotateCost s := by
  have hk := keys_le (E := Fin m) (d := d) (s := s) (by simpa using f)
  have hu := tab_time (lookup_time p f)
  simp only [rotateM,time_bind,time_charge,val_charge,rotateCost]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ f.edges) _)
    (Nat.add_le_add (hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)) le_rfl)

theorem siteOf_pack (x : Input) : siteOf (pack x.2.1).val = loc x := by
  funext a
  simp only [siteOf,pack_val,loc]

#print axioms rotateM_val
#print axioms rotateM_time
end FPTASBoth.Ising.Explicit

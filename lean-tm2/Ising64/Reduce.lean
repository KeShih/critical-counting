import Ising64.Weights
import Ising64.Shrink

/-! A local reduction normalizes, selects and restores weight.
Zero-mass reductions produce the empty list without division. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {A : Type} {n N M D z c : ℕ}

def reduceM (g : Engine A) (M : ℕ) (m : Mix A) : TimeM (Mix A) := do
  let a ← massM m
  let b ← eqQ a 0
  if b then TimeM.charge [] 1
  else
    let t ← divQ 1 a
    let u ← timesM t m
    let v ← shrinkM g M u
    timesM a v

@[simp] theorem reduceM_val (g : Engine A) (M : ℕ) (m : Mix A) :
    (reduceM g M m).val = reduce (matrix g) M m := by
  simp only [reduceM,val_bind,massM_val,eqQ_val,decide_eq_true_eq,reduce]
  split <;> simp [normalize]

def reduceCost (N M z c : ℕ) :=
  sumCost N 2 z z + (scalar z + (scalar z + (timesCost N z +
    (shrinkCost N M z c + timesCost M z))))

theorem reduceM_time [Fintype A] [DecidableEq A] {g : Engine A} {m : Mix A}
    (ht : Tame g n z c) (hl : m.length ≤ N) (hs : Short n m)
    (h : Slice D m) (hn : N.size ≤ z) (hd : D.size ≤ z) (hm : M.size ≤ z)
    (hM : 1 ≤ M) :
    (reduceM g M m).time ≤ reduceCost N M z c := by
  have ha := h.total hd
  simp only [reduceM,time_bind,massM_val,eqQ_val,decide_eq_true_eq,eqQ_time,reduceCost]
  refine Nat.add_le_add (massM_time h hl hd) (Nat.add_le_add
    (arithmetic (by omega) (by rw [sizeQ_zero]; omega)) ?_)
  split
  · rw [time_charge,timesCost]
    omega
  next hz =>
    obtain ⟨R,hr,hrd,hg⟩ := normalize_grid h hz
    have hu := normalized_prob h.pos hz
    have hu' : Slice R (normalize m) := ⟨hr,hg,hu.1,hu.2.le⟩
    have hul : (normalize m).length ≤ N := by
      rw [normalize,times,List.length_map]; exact hl
    have hv := shrink_prob (matrix g) hM hu
    have hv' : Slice M (shrink (matrix g) M (normalize m)) := by
      refine ⟨hM,?_,hv.1,hv.2.le⟩
      intro p hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact Integral.inv hM
    have hi := sizeQ_inv_le (mass m)
    simp only [time_bind,divQ_time,divQ_val,one_div,timesM_val,shrinkM_val]
    exact Nat.add_le_add (arithmetic (by rw [sizeQ_one]; omega) (by omega))
      (Nat.add_le_add (h.scale_time (by omega) hd hl)
        (Nat.add_le_add (shrinkM_time ht hul (hs.times _) hu' hn
          ((Nat.size_le_size hrd).trans hd) hm)
          (hv'.scale_time (by omega) hm (shrink_size _ _ _))))

#print axioms reduceM_val
#print axioms reduceM_time
end CriticalCounting.Threshold.Spin.Fast.Meter

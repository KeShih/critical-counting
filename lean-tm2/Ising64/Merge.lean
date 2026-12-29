import Ising64.Reduce

/-! Balanced merge tree. The maximum input width W bounds the
list traversal at every split. The more precise local width bound
ensures that each leaf fits inside a single reduction. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {A : Type} {n W M D z c : ℕ}

def batchM (g : Engine A) (M : ℕ) : ℕ → Mix A → TimeM (Mix A)
  | 0, m => reduceM g M m
  | k+1, m => do
    let p ← TimeM.charge (m.take (m.length/2),m.drop (m.length/2)) (6*m.length+8)
    let l ← batchM g M k p.1
    let r ← batchM g M k p.2
    let u ← TimeM.charge (l ++ r) (l.length+2)
    reduceM g M u

@[simp] theorem batchM_val (g : Engine A) (M k : ℕ) (m : Mix A) :
    (batchM g M k m).val = batch (matrix g) M k m := by
  induction k generalizing m with
  | zero => exact reduceM_val _ _ _
  | succ k ih => simp only [batchM,val_bind,val_charge,ih,reduceM_val,batch]

def nodeCost (W M z c : ℕ) := (6*W+8)+(M+2)+reduceCost (2*M) M z c
def treeCost (k W M z c : ℕ) := 2^(k+1)*nodeCost W M z c

theorem batchM_time [Fintype A] [DecidableEq A] {g : Engine A} {m : Mix A} {k : ℕ}
    (ht : Tame g n z c) (hl : m.length ≤ M*2^k) (hw : m.length ≤ W) (hs : Short n m)
    (h : Slice D m) (hn : (2*M).size ≤ z) (hd : (D*M).size ≤ z) (hM : 1 ≤ M) :
    (batchM g M k m).time + nodeCost W M z c ≤ treeCost k W M z c := by
  have hm : M.size ≤ z := (Nat.size_le_size (show M ≤ 2*M by omega)).trans hn
  have hD := (Nat.size_le_size (Nat.le_mul_of_pos_right D hM)).trans hd
  induction k generalizing m with
  | zero =>
    rw [pow_zero,mul_one] at hl
    have ha := reduceM_time ht (show m.length ≤ 2*M by omega) hs h hn hD hm hM
    rw [batchM,treeCost,pow_one,two_mul]
    exact Nat.add_le_add_right (ha.trans (Nat.le_add_left _ _)) _
  | succ k ih =>
    let i := m.length/2
    let l := m.take i
    let r := m.drop i
    have hll : l.length = min i m.length := List.length_take
    have hrl : r.length = m.length - i := List.length_drop
    rw [pow_succ,← Nat.mul_assoc] at hl
    have hsl : Short n l := fun _ hx => hs _ (List.mem_of_mem_take hx)
    have hsr : Short n r := fun _ hx => hs _ (List.mem_of_mem_drop hx)
    have xl := ih (m := l) (by unfold i at hll; omega) (by omega) hsl (h.take i)
    have xr := ih (m := r) (by unfold i at hrl; omega) (by omega) hsr (h.drop i)
    have cl := batch_size (matrix g) M k l
    have cr := batch_size (matrix g) M k r
    have hc := join_slice (matrix g) k hM h i
    have hu := (short_batch (matrix g) M k hsl).append (short_batch (matrix g) M k hsr)
    have hv := reduceM_time ht (N := 2*M) (by rw [List.length_append]; omega)
      hu hc hn hd hm hM
    simp only [batchM,time_bind,val_charge,time_charge,batchM_val]
    change (6*m.length+8)+((batchM g M k l).time+((batchM g M k r).time+
      (((batch (matrix g) M k l).length+2)+(reduceM g M
        (batch (matrix g) M k l ++ batch (matrix g) M k r)).time)))+
          nodeCost W M z c ≤ treeCost _ _ _ _ _
    rw [show treeCost (k+1) W M z c = 2*treeCost k W M z c by
      unfold treeCost; rw [pow_succ',mul_assoc]]
    unfold nodeCost at xl xr ⊢
    omega

#print axioms batchM_val
#print axioms batchM_time
end CriticalCounting.Threshold.Spin.Fast.Meter

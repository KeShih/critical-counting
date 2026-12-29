import Ising64.Weights

/-! Multiplication of a signed-list mixture by a scalar. Rationals
are stored in canonical form, so a sign test or zero test reads the
sign and the empty-numerator flag. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {A : Type} {D n W z : ℕ} {r : ℚ} {m : Mix A}

def pruneM (x : Mix A) : TimeM (Mix A) :=
  filterL (fun p => TimeM.charge (decide (p.1 ≠ 0)) 3) x

@[simp] theorem pruneM_val (x : Mix A) : (pruneM x).val = prune x := by
  simp only [pruneM,filterL_val,val_charge,prune]

theorem pruneM_time {x : Mix A} (h : x.length ≤ W) :
    (pruneM x).time ≤ W*3+W+1 := by
  rw [pruneM,filterL_time]
  exact Nat.add_le_add_right (Nat.add_le_add ((sum_map_le_mul x _ 3
    (fun _ _ => le_rfl)).trans (Nat.mul_le_mul_right _ h)) h) _

def flipRow (r : ℚ) (p : ℚ × SList A) : TimeM (ℚ × SList A) := do
  let v ← mulQ p.1 |r|
  TimeM.charge (v,signL (decide (0 ≤ r)) p.2) (4*p.2.length+5)

@[simp] theorem flipRow_val (r : ℚ) (p : ℚ × SList A) :
    (flipRow r p).val = (p.1*|r|,signL (decide (0 ≤ r)) p.2) := rfl

def signedM (r : ℚ) (m : Mix A) : TimeM (Mix A) := do
  let a ← massM m
  let b ← subQ 1 |r|
  let w ← mulQ a b
  let y ← mapL (flipRow r) m
  pruneM ((w,[])::y)

@[simp] theorem signedM_val (r : ℚ) (m : Mix A) :
    (signedM r m).val = mulR r m := by
  simp only [signedM,val_bind,massM_val,subQ_val,mulQ_val,mapL_val,flipRow_val,
    pruneM_val,mulR]

theorem abs_bits (x : ℚ) : sizeQ |x| = sizeQ x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,sizeQ_neg]

def signedCost (n W z : ℕ) :=
  sumCost W 2 z z + (scalar z + (scalar z +
    (W*((scalar z+(4*n+5))+1)+1 + ((W+1)*3+(W+1)+1))))

theorem signedM_time (h : Slice D m) (hs : Short n m) (hl : m.length ≤ W)
    (hd : D.size ≤ z) (hr : sizeQ r ≤ 10*z+10) :
    (signedM r m).time ≤ signedCost n W z := by
  have h₁ := sizeQ_one
  have h₂ := abs_bits r
  have h₃ := sizeQ_sub_le 1 |r|
  have h₄ := h.total hd
  have hu (p) (hp : p ∈ m) :
      (flipRow r p).time ≤ scalar z+(4*n+5) := by
    have hx := h.width hd p hp
    rw [flipRow,time_bind,mulQ_time,time_charge]
    exact Nat.add_le_add (arithmetic (by omega) (by omega))
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hs p hp)) _)
  simp only [signedM,time_bind,massM_val,subQ_time,subQ_val,mulQ_time,mapL_val,signedCost]
  exact Nat.add_le_add (massM_time h hl hd) (Nat.add_le_add (arithmetic (by omega) (by omega))
    (Nat.add_le_add (arithmetic (by omega) (by omega)) (Nat.add_le_add
      ((map_time hu).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _))
      (pruneM_time (by rw [List.length_cons,List.length_map]; omega)))))

#print axioms signedM_val
#print axioms signedM_time
end CriticalCounting.Threshold.Spin.Fast.Meter

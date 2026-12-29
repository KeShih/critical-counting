import Ising64.Center

/-! Strict, left-to-right minimization with a stored score vector.
Each round reads one row of the centered matrix. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks CriticalCounting.Walks.Cost

variable {n N z M D B : ℕ}

def select (sc : Vec n) : List (Fin n) → Fin n → TimeM (Fin n)
  | [], j => charge j 1
  | i::is, j => do
    let b ← ltQ (sc i) (sc j)
    let next ← charge (if b then i else j) 5
    select sc is next

@[simp] theorem select_val (sc : Vec n) (l : List (Fin n)) (j : Fin n) :
    (select sc l j).val = l.foldl (fun k i => if sc i < sc k then i else k) j := by
  induction l generalizing j with
  | nil => rfl
  | cons i is ih => simp [select,ih]

theorem select_time (sc : Vec n) (l : List (Fin n)) (j : Fin n)
    (hs : ∀ i, sizeQ (sc i) ≤ 100*z+100) :
    (select sc l j).time ≤ l.length*(scalar z + 5) + 1 := by
  induction l generalizing j with
  | nil => simp [select]
  | cons i is ih =>
    rw [select,time_bind,ltQ_time,time_bind,time_charge,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (arithmetic (hs i) (hs j)) (Nat.add_le_add_left (ih _) 5)).trans_eq
      (by ring)

def move (x g : ℚ) : TimeM ℚ := do
  let t ← mulQ 2 g
  let y ← addQ x t
  charge y 5

@[simp] theorem move_val (x g : ℚ) : (move x g).val = x + 2*g := rfl

def moves (G : Mat n) (start : Fin n) : ℕ → Vec n → TimeM (List (Fin n))
  | 0, _ => charge [] 1
  | k+1, sc => do
    let i ← select sc (List.finRange n) start
    let next ← tab fun j => move (sc j) (G i j)
    let rest ← moves G start k next
    charge (i::rest) 3

@[simp] theorem moves_val (G : Mat n) (start : Fin n) (k : ℕ) (sc : Vec n) :
    (moves G start k sc).val = herdAux G start k sc := by
  induction k generalizing sc with
  | zero => rfl
  | succ k ih =>
    simp only [moves,herdAux,val_bind,select_val,tab_val,move_val,ih,val_charge,argminFrom]

def turnCost (N z : ℕ) :=
  N*(scalar z+5)+1 + (tabCost N (scalar z + (scalar z + 5)) + 3)

theorem move_time {x g : ℚ} (hx : sizeQ x ≤ 20*z+20) (hg : sizeQ g ≤ 20*z+20) :
    (move x g).time ≤ scalar z + (scalar z + 5) := by
  have h₂ : sizeQ 2 = 3 := by decide
  have ht := sizeQ_mul_le 2 g
  simp only [move,time_bind,mulQ_time,mulQ_val,addQ_time,time_charge]
  exact Nat.add_le_add (arithmetic (by omega) (by omega))
    (Nat.add_le_add (arithmetic (by omega) (by omega)) le_rfl)

theorem moves_time (G : Mat n) (start : Fin n) (hn : n ≤ N) (hm : M.size ≤ z)
    (hd : D.size ≤ 4*z+4) (hb : B.size ≤ 10*z+10)
    (hg : ∀ i j, Wit (G i j) D B) (k t : ℕ) (hkt : k+t ≤ M)
    (sc : Vec n) (hs : ∀ i, Wit (sc i) D ((2*t+1)*B)) :
    (moves G start k sc).time ≤ k * turnCost N z + 1 := by
  induction k generalizing t sc with
  | zero => simp [moves]
  | succ k ih =>
    have hu : (2*t+1).size ≤ z+4 := by
      have ht := (Nat.size_le_size (by omega : t ≤ M)).trans hm
      have h1 := size_one
      have h2 : Nat.size 2 = 2 := by decide
      have hw := size_add_le (2*t) 1
      have hy := size_mul_le 2 t
      omega
    have hsc (i) : sizeQ (sc i) ≤ 20*z+20 :=
      (hs i).sizeQ_le.trans (by have := size_mul_le (2*t+1) B; omega)
    have hmin := select_time sc (List.finRange n) start
      (z := z) (fun i => (hsc i).trans (by omega))
    rw [List.length_finRange] at hmin
    have hrow (i : Fin n) := tab_fin hn (fun j =>
      move_time (hsc j) ((hg i j).sizeQ_le.trans (by omega)))
    have next (i j : Fin n) : Wit (sc j + 2 * G i j) D ((2*(t+1)+1)*B) := by
      have hw := ((Wit.natCast 2).mul (hg i j)).congr_D (one_mul D)
      rw [Nat.cast_ofNat] at hw
      exact ((hs j).add hw).mono (le_of_eq (by ring))
    rw [moves,time_bind,time_bind,tab_val,time_bind,time_charge]
    simp only [move_val]
    refine le_trans (Nat.add_le_add
      (hmin.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _))
      (Nat.add_le_add (hrow _) (Nat.add_le_add
        (ih (t+1) (by omega) _ (next _)) le_rfl))) ?_
    rw [Nat.succ_mul,turnCost]
    exact le_of_eq (by ring)

#print axioms moves_val
#print axioms moves_time
end CriticalCounting.Threshold.Spin.Fast.Meter

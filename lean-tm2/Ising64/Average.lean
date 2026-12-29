import Ising64.Streams
import Ising64.Widths
import Ising64.Units

/-! Costed averaging. The pool concatenates d stored cells with
weight 1/d. The two branches use the offset-dependent probability. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {A : Type} {D d n m s W N : ℕ} {x y : Mix A}

theorem Profile.increase (h : Profile n W D x) (hn : n ≤ N) {V : ℕ} (hw : W ≤ V) :
    Profile N V D x :=
  ⟨h.den,h.law,h.grid,h.width.trans hw,h.short.enlarge hn⟩

def poolM (v : Fin d → Mix A) : TimeM (Mix A) := do
  let b ← divQ 1 (d:ℚ)
  let ii ← TimeM.charge (List.finRange d) (2*d+1)
  flatM (fun i => do
    let u ← TimeM.charge (v i) 4
    timesM b u) ii

@[simp] theorem poolM_val (v : Fin d → Mix A) : (poolM v).val = pool v := by
  simp only [poolM,val_bind,divQ_val,one_div,val_charge,flatM_val,timesM_val,pool]

def poolCost (s : ℕ) :=
  scalar (grain s) + (2*unitSize s+1 +
    flatCost (unitSize s) (2*breadth s) (4+timesCost (2*breadth s) (grain s)))

theorem poolM_time (f : Limits m d s) {v : Fin d → Mix A}
    (hv : ∀ i, Profile n (2*breadth s) D (v i)) (hd : D.size ≤ grain s) :
    (poolM v).time ≤ poolCost s := by
  have hu := nat_bits f (le_refl d)
  have hi := sizeQ_inv_le (d:ℚ)
  simp only [poolM,time_bind,divQ_time,divQ_val,one_div,time_charge,val_charge,poolCost]
  refine Nat.add_le_add (arithmetic (by rw [sizeQ_one]; omega) (by omega))
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ f.block) _)
      (flatM_time (by simpa using f.block) ?_))
  intro i _
  simp only [time_bind,val_bind,time_charge,val_charge,timesM_val,times,List.length_map]
  exact ⟨Nat.add_le_add le_rfl ((hv i).slice.scale_time (by omega) hd (hv i).width),
    (hv i).width⟩

def chooseM (j : Fin d) (x y : Mix A) : TimeM (Mix A) := do
  let a ← subQ d j.val
  let b ← subQ a 1
  let w ← divQ b a
  let u ← subQ 1 w
  let l ← timesM w x
  let r ← timesM u y
  TimeM.charge (l++r) (l.length+3)

@[simp] theorem chooseM_val (j : Fin d) (x y : Mix A) :
    (chooseM j x y).val = Mixture.choose j x y := by
  simp only [chooseM,val_bind,subQ_val,divQ_val,timesM_val,val_charge,
    Mixture.choose,combine,weightLeft]

def chooseCost (s : ℕ) :=
  let a := scalar (grain s)
  let b := timesCost (breadth s) (grain s)
  a+(a+(a+(a+(b+(b+(breadth s+3))))))

theorem chooseM_time (j : Fin d) (f : Limits m d s)
    (hx : Profile n (breadth s) (breadth s) x) (hy : Profile n (breadth s) (breadth s) y) :
    (chooseM j x y).time ≤ chooseCost s := by
  have hd := nat_bits f (le_refl d)
  have hj := nat_bits f j.isLt.le
  have ha := sizeQ_sub_le d j.val
  have hb := offset_bits f j
  have hw := sizeQ_div_le ((d:ℚ)-j.val-1) ((d:ℚ)-j.val)
  have hu := sizeQ_sub_le 1 (((d:ℚ)-j.val-1)/((d:ℚ)-j.val))
  have h₁ := sizeQ_one
  simp only [chooseM,time_bind,subQ_val,divQ_val,subQ_time,divQ_time,timesM_val,
    time_charge,times,List.length_map,chooseCost]
  exact Nat.add_le_add (arithmetic (by omega) (by omega))
    (Nat.add_le_add (arithmetic (by omega) (by omega))
    (Nat.add_le_add (arithmetic (by omega) (by omega))
    (Nat.add_le_add (arithmetic (by omega) (by omega))
    (Nat.add_le_add (hx.slice.scale_time (by omega) (breadth_bits s) hx.width)
    (Nat.add_le_add (hy.slice.scale_time (by omega) (breadth_bits s) hy.width)
      (Nat.add_le_add_right hx.width _))))))

#print axioms poolM_time
#print axioms chooseM_time
end CriticalCounting.Threshold.Spin.Fast.Meter

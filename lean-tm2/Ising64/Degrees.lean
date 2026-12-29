import Ising64.Core
import Ising64.Units

/-! Find the actual maximum degree, scanning the list once per
vertex. Row endpoints and the counters occupy address words. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Fast
open CriticalCounting.Threshold.Spin.Fast.Meter CriticalCounting.Walks.Cost
open FPTASBoth.Ising.Uniform

def Narrow (s : ℕ) (rows : List Row) := ∀ r ∈ rows, sizeQ r.2.2 ≤ 4*s+24

structure Dimensions (x : Input) (s : ℕ) : Prop where
  fit : Limits x.2.1.length (block x) s
  vertices : x.1 ≤ unitSize s
  small : Narrow s x.2.1

def degreeM (rows : List Row) (i : ℕ) : TimeM ℕ := do
  let l ← mapL (fun r => TimeM.charge (ends i r) 7) rows
  tally l

@[simp] theorem degreeM_val (rows : List Row) (i : ℕ) :
    (degreeM rows i).val = degreeAt rows i := by
  simp only [degreeM,val_bind,tally_val,mapL_val,val_charge,degreeAt]

def degreeCost (s : ℕ) := labels s*(7+1)+1 + (1+labels s*(2*(slots s).size+4))

theorem degreeM_time {rows : List Row} {s : ℕ} (hr : rows.length ≤ labels s) (i : ℕ) :
    (degreeM rows i).time ≤ degreeCost s := by
  have he (r : Row) (_ : r ∈ rows) : ends i r ≤ 2 := by
    unfold ends
    split_ifs <;> decide
  have h := (sum_map_le_mul rows (ends i) 2 he).trans
    (show rows.length*2 ≤ slots s by rw [mul_comm]; exact Nat.mul_le_mul_left _ hr)
  have hc := tally_time (Nat.size_le_size h)
  rw [List.length_map] at hc
  simp only [degreeM,time_bind,mapL_val,val_charge,degreeCost]
  exact Nat.add_le_add ((map_time (u := 7) (fun _ _ => le_rfl)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _))
    (hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _))

def peakM : List ℕ → ℕ → TimeM ℕ
  | [], p => TimeM.charge p 1
  | a::l, p => do
    let q ← TimeM.charge (max p a) 4
    peakM l q

@[simp] theorem peakM_val (l : List ℕ) (p : ℕ) : (peakM l p).val = l.foldl max p := by
  induction l generalizing p <;> simp [peakM, *]

theorem peakM_time (l : List ℕ) (p : ℕ) : (peakM l p).time = 4*l.length+1 := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    rw [peakM,time_bind,time_charge,ih,List.length_cons]; omega

def blockM (x : Input) : TimeM ℕ := do
  let vs ← TimeM.charge (List.range x.1) (2*x.1+1)
  let degrees ← mapL (degreeM x.2.1) vs
  let b ← peakM degrees 3
  TimeM.charge (b-1) 2

@[simp] theorem blockM_val (x : Input) : (blockM x).val = block x := by
  simp only [blockM,val_bind,val_charge,mapL_val,degreeM_val,peakM_val,block,band]

def blockCost (s : ℕ) :=
  2*unitSize s+1 + (unitSize s*(degreeCost s+1)+1 + (4*unitSize s+1+2))

theorem blockM_time {x : Input} {s : ℕ} (h : Dimensions x s) :
    (blockM x).time ≤ blockCost s := by
  have hn := h.vertices
  simp only [blockM,time_bind,time_charge,val_charge,peakM_time,mapL_val,
    List.length_map,List.length_range,blockCost]
  refine Nat.add_le_add (by omega) (Nat.add_le_add ?_ (by omega))
  exact (map_time (f := degreeM x.2.1) (fun i _ => degreeM_time h.fit.edges i)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simpa using hn)) _)

#print axioms blockM_val
#print axioms blockM_time
end FPTASBoth.Ising.Explicit

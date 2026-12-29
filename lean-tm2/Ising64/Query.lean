import Ising64.Counts

/-!
The common denominator (d²)^(h+1) cancels in conditional probabilities.
A zero numerator for the conditioning event gives the zero oracle.
Only the integer count is computed for each query.
-/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

def rowWork : Work rowCost :=
  ((Work.const 1).add ((Work.const 6).mul Work.unit)).add
    ((Work.const 1).add (Work.unit.mul (((Work.const 2).mul countWork).add (Work.const 4))))

def cellWork : Work cellCost :=
  (((Work.const 4).mul (smallWork.add (Work.const 1))).mul (countWork.add (Work.const 1))).add
    (((countWork.add countWork).add (Work.const 1)).add
      ((Work.const 24).add ((Work.const 4).mul labelsWork)))

def layerWork : Work layerCost :=
  ((Work.const 1).add (slotsWork.mul (rowWork.add (Work.const 8)))).add
    ((Work.const 1).add (keysWork.mul (cellWork.add (Work.const 8))))

def totalWork : Work totalCost :=
  (((Work.const 1).add (keysWork.mul (Work.const (6+8)))).add
    (depthWork.mul layerWork)).add rowWork

variable {E : Type} [DecidableEq E] {d s : ℕ} [NeZero d] (L : Layout E d)
  (a : Slot E) (S : Finset E) (b : Key E d) (h : ℕ)

def quota (d h : ℕ) := (d^2)^(h+1)

def query (T : ℕ) (H : Finset E) : ℚ :=
  if Disjoint S H then (L.numerator a b H h:ℚ) / T else 0

theorem query_eq (H : Finset E) : query L a S b h (L.numerator a b ∅ h) H =
    L.avoid a S b h H / L.avoid a S b h ∅ := by
  have hd := NeZero.pos d
  rw [query,Layout.avoid,Layout.avoid,ite_eq_left (by simp : Disjoint S (∅ : Finset E))]
  split
  · exact (div_div_div_cancel_right₀ (by positivity) _ _).symm
  · simp

theorem list_div (l : List ℚ) (q : ℚ) : l.sum/q = (l.map fun x => x/q).sum := by
  induction l <;> simp [add_div, *]

theorem query_dot (x y : SList (Slot E)) :
    dotLists (network E) (query L a S b h (L.numerator a b ∅ h)) x y =
      oracle L a S h b x y := by
  rw [oracle,Layout.oracle,dotLists,dotLists,list_div]
  apply congrArg List.sum
  rw [List.map_map]
  refine List.map_congr_left fun l _ => ?_
  dsimp only [Function.comp_apply]
  rw [list_div,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  dsimp only [Function.comp_apply,dotTerm]
  split
  · rw [query_eq,query_eq,← sub_div,← mul_div_assoc]
  · simp

theorem query_wit (T : ℕ) (H : Finset E) : Wit (query L a S b h T H) (max T 1) (quota d h) := by
  have hp : 0 < max T 1 := by omega
  rw [query]
  split
  · by_cases ht : T = 0
    · rw [ht,Nat.cast_zero,div_zero]
      exact (Wit.zero (by omega)).mono (Nat.zero_le _)
    · rw [max_eq_left (by omega : 1 ≤ T),div_eq_mul_inv]
      have hw := (Wit.natCast (L.numerator a b H h)).mul (Wit.inv_nat (by omega : 0 < T))
      rw [one_mul,mul_one] at hw
      exact hw.mono (L.numerator_le a b H h)
  · exact (Wit.zero hp).mono (Nat.zero_le _)

variable [Fintype E] [Address E]

def ask (T : ℕ) (H : Finset E) : TimeM ℚ := do
  let yes ← TimeM.charge (decide (Disjoint S H)) (4*(S.card+1)*(H.card+1))
  if yes then
    let N ← total L a b H h
    let q ← castQ N
    let r ← castQ T
    divQ q r
  else TimeM.charge 0 1

@[simp] theorem ask_val (T : ℕ) (H : Finset E) :
    (ask L a S b h T H).val = query L a S b h T H := by
  by_cases hj : Disjoint S H <;> simp [ask,query,hj,castQ,divQ]

def askCost (s : ℕ) :=
  4*(labels s+1)*(labels s+1) +
    (totalCost s + (countBits s+1 + (countBits s+1 + (countBits s+1+(countBits s+1)+1)^2))) + 1

def askWork : Work askCost :=
  let u := labelsWork.add (Work.const 1)
  let c := countWork.add (Work.const 1)
  ((((Work.const 4).mul u).mul u).add
    (totalWork.add (c.add (c.add (((c.add c).add (Work.const 1)).pow 2))))).add (Work.const 1)

theorem ask_time (T : ℕ) (H : Finset E) (f : Limits (Fintype.card E) d s)
    (hh : h+1 ≤ depth s) (ht : T ≤ quota d h) :
    (ask L a S b h T H).time ≤ askCost s := by
  have hs := (card_le_univ S).trans f.edges
  have hu := (card_le_univ H).trans f.edges
  have hc := bits_num f hh ht
  have hw := bits_num f hh (L.numerator_le a b H h)
  have hn := total_time L b H f a hh
  have htest : 4*(S.card+1)*(H.card+1) ≤ 4*(labels s+1)*(labels s+1) := by gcongr
  by_cases hy : Disjoint S H
  · simp only [ask,time_bind,val_charge,time_charge,decide_eq_true_eq,ite_eq_left hy,askCost,
      total_val,castQ,divQ,sizeQ_natCast,sizeN]
    apply le_trans _ (Nat.le_add_right _ 1)
    gcongr
  · simp only [ask,time_bind,val_charge,time_charge,decide_eq_true_eq,ite_eq_right hy,askCost]
    omega

#print axioms query_dot
#print axioms ask_time
end CriticalCounting.Threshold.Spin.Fast.Meter

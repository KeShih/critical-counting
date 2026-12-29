import CriticalCounting.Walks.Cost.IsingBaseHerd
import Mathlib.Logic.Equiv.Fin.Basic

/-! Dense tables for the bit-cost evaluator.

The only address types used below are finite intervals, Booleans and
fixed products thereof. A table is materialized by an array in this
order. Each write and its index bookkeeping cost a constant number of
address operations in addition to the body. Reads return references to
immutable entries. The final address tariff is applied to all steps.
-/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost

class Address (ι : Type) [Fintype ι] where
  index : ι ≃ Fin (Fintype.card ι)

instance {n : ℕ} : Address (Fin n) :=
  ⟨finCongr (Fintype.card_fin _).symm⟩

instance : Address Bool :=
  ⟨finTwoEquiv.symm.trans (finCongr Fintype.card_bool.symm)⟩

instance {I J : Type} [Fintype I] [Fintype J] [Address I] [Address J] : Address (I × J) :=
  ⟨((Address.index (ι := I)).prodCongr (Address.index (ι := J))).trans
    (finProdFinEquiv.trans (finCongr (by simp)))⟩

variable {ι α β : Type} [Fintype ι] [Address ι]

def tab (f : ι → TimeM α) : TimeM (ι → α) :=
  let e := Address.index (ι := ι)
  let a := Array.ofFn fun i => f (e.symm i)
  ⟨fun i => (a[(e i).val]'(by simp [a])).val,
    1 + ∑ i, ((f i).time + 8)⟩

@[simp] theorem tab_val (f : ι → TimeM α) :
    (tab f).val = fun i => (f i).val := by
  funext i
  simp [tab]

theorem tab_time {f : ι → TimeM α} {u : ℕ} (h : ∀ i, (f i).time ≤ u) :
    (tab f).time ≤ 1 + Fintype.card ι * (u+8) := by
  refine Nat.add_le_add_left (le_trans (sum_le_sum (s := univ)
    (fun i _ => Nat.add_le_add_right (h i) 8)) ?_) 1
  simp

theorem map_time {f : α → TimeM β} {l : List α} {u : ℕ} (h : ∀ x ∈ l, (f x).time ≤ u) :
    (mapL f l).time ≤ l.length * (u+1) + 1 := by
  rw [mapL_time,mul_add,mul_one]
  exact Nat.add_le_add_right (Nat.add_le_add_right (sum_map_le_mul l _ _ h) _) _

/-- An array with the same indexing as a supplied list. -/
def pack (l : List α) : TimeM (Fin l.length → α) :=
  let a := l.toArray
  ⟨fun i => a[i.val]'(by simp [a]), 2*l.length+1⟩

@[simp] theorem pack_val (l : List α) : (pack l).val = fun i => l[i.val] := by
  funext i
  simp [pack]

@[simp] theorem pack_time (l : List α) : (pack l).time = 2*l.length+1 := rfl

/-- Schoolbook multiplication with a rectangular array of digit products. -/
def rect (x y : ℕ) : TimeM ℕ :=
  charge (x*y) (4*(x.size+1)*(y.size+1))

@[simp] theorem rect_val (x y : ℕ) : (rect x y).val = x*y := rfl
@[simp] theorem rect_time (x y : ℕ) :
    (rect x y).time = 4*(x.size+1)*(y.size+1) := rfl

def tally : List ℕ → TimeM ℕ
  | [] => charge 0 1
  | a :: l => do
    let b ← tally l
    let c ← addN a b
    charge c 3

@[simp] theorem tally_val (l : List ℕ) : (tally l).val = l.sum := by
  induction l <;> simp [tally,addN, *]

theorem tally_time {l : List ℕ} {b : ℕ} (h : l.sum.size ≤ b) :
    (tally l).time ≤ 1+l.length*(2*b+4) := by
  induction l with
  | nil => simp [tally]
  | cons a l ih =>
    rw [List.sum_cons] at h
    have ha := (Nat.size_le_size (Nat.le_add_right a l.sum)).trans h
    have hl := (Nat.size_le_size (Nat.le_add_left l.sum a)).trans h
    have hu := ih hl
    simp only [tally,time_bind,tally_val,addN,sizeN,time_charge,List.length_cons]
    rw [Nat.succ_mul]
    omega

#print axioms tab_val
#print axioms tally_time
end CriticalCounting.Threshold.Spin.Fast.Meter

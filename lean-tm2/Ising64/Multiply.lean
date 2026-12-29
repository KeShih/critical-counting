import Ising64.Memory
import CriticalCounting.Walks.Cost.IsingFinalTime

/-! A product of reduced rationals grows linearly in the number of
factors. Charge for materializing the list as well as multiplying it. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost.IsingRun

variable {A : Type}

def multiply (f : A → TimeM ℚ) (l : List A) : TimeM ℚ := do
  let u ← mapL f l
  prodM u

@[simp] theorem multiply_val (f : A → TimeM ℚ) (l : List A) :
    (multiply f l).val = (l.map fun x => (f x).val).prod := by
  simp only [multiply,val_bind,mapL_val,prodM_val]

def multBits (n b : ℕ) := n*b+2
def multCost (n b c : ℕ) := n*(c+1)+1+n*((n+1)*b+3)^2

theorem multiply_bound {f : A → TimeM ℚ} {l : List A} {n b c : ℕ} (hn : l.length ≤ n)
    (h : ∀ x ∈ l, sizeQ (f x).val ≤ b ∧ (f x).time ≤ c) :
    sizeQ (multiply f l).val ≤ multBits n b ∧ (multiply f l).time ≤ multCost n b c := by
  let u := l.map fun x => (f x).val
  have hu : u.length ≤ n := by simpa only [u,List.length_map] using hn
  have hv (y) (hy : y ∈ u) : sizeQ y ≤ b := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (h _ hx).1
  have hp := prodM_time u hv
  have hs := sizeQ_prod_le u hv
  have hm := map_time (f := f) (l := l) (u := c) (fun x hx => (h x hx).2)
  rw [multiply_val,multiply,time_bind,mapL_val]
  exact ⟨hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _),
    Nat.add_le_add (hm.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _))
      (hp.trans (by gcongr))⟩

#print axioms multiply_bound
end CriticalCounting.Threshold.Spin.Fast.Meter

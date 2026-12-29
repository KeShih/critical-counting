import Ising64.Budget
import Ising64.Deck

/-! A loop invariant for one of the two branch iterations.
At each passage through the loop the denominator is M again. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {E : Type} {s d c : ℕ}

abbrev Branch (E : Type) := Mix (Slot E) → TimeM (Mix (Slot E))

def cycleLoop (b M : ℕ) (g : Engine (Slot E)) (u : Branch E) : ℕ → TimeM (Mix (Slot E))
  | 0 => TimeM.charge blank 1
  | j+1 => do
    let x ← cycleLoop b M g u j
    let m ← u x
    let y ← batchM g M b m
    TimeM.charge y 3

theorem cycleLoop_val (b M : ℕ) (g : Engine (Slot E)) (u : Branch E) {U : Mix (Slot E) → Mix (Slot E)}
    (hu : ∀ x, (u x).val = U x) (j : ℕ) :
    (cycleLoop b M g u j).val = iterate b (matrix g) M U j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [cycleLoop,val_bind,ih,hu,batchM_val,val_charge,iterate]

def cycleM (s d : ℕ) (g : Engine (Slot E)) (u : Branch E) :=
  cycleLoop (levels d (breadth s)) (breadth s) g u

theorem cycleM_val (g : Engine (Slot E)) (u : Branch E) {U : Mix (Slot E) → Mix (Slot E)}
    (hu : ∀ x, (u x).val = U x) (j : ℕ) :
    (cycleM s d g u j).val = iterate (levels d (breadth s)) (matrix g) (breadth s) U j :=
  cycleLoop_val _ _ g u hu j

variable [Fintype E] [DecidableEq E] [NeZero d]

def CycleBound (s d c : ℕ) (u : Branch E) :=
  ∀ x, Parcel s x → Result s d (u x).val ∧ (u x).time ≤ c

def cycleCost (s c : ℕ) := 1+rounds s*(c+(mergeCost s+3))

theorem cycleM_bound {g : Engine (Slot E)} {u : Branch E}
    (f : Limits (Fintype.card E) d s)
    (hg : Tame g (Fintype.card E) (budget s) (kernelCost s))
    (hu : CycleBound s d c u) (j : ℕ) :
    Parcel s (cycleM s d g u j).val ∧
    (cycleM s d g u j).time ≤ 1+j*(c+(mergeCost s+3)) := by
  unfold cycleM
  have hm := breadth_pos f.pos
  induction j with
  | zero =>
    rw [zero_mul,add_zero]
    exact ⟨blank_profile _ hm hm,le_rfl⟩
  | succ j ih =>
    obtain ⟨⟨D,hD,p⟩,ht⟩ := hu _ ih.1
    have hv := merge_bound f hg p hD
    rw [cycleLoop]
    constructor
    · simp only [val_bind,val_charge,batchM_val]
      exact ⟨hm,batch_prob _ hm p.law _,grid_prob_batch _ _ hm p.law,
        batch_size _ _ _ _,short_batch _ _ _ p.short⟩
    · simp only [time_bind,time_charge]
      rw [Nat.succ_mul j,← Nat.add_assoc 1]
      exact Nat.add_le_add ih.2 (Nat.add_le_add ht (Nat.add_le_add hv le_rfl))

#print axioms cycleM_val
#print axioms cycleM_bound
end CriticalCounting.Threshold.Spin.Fast.Meter

import Ising64.Stage

/-! Materialize each successive deck once. Every entry of the new
deck has random access to the preceding deck. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {E : Type} [DecidableEq E] [Fintype E] [Address E] {d : ℕ} [NeZero d]
  (L : Layout E d) (t : E → ℚ) (s : ℕ) (a : Slot E) (S : Finset E)

def backM : ℕ → ℕ → TimeM (Deck E d)
  | _, 0 => tab fun _ => TimeM.charge blank 2
  | h, j+1 => do
    let v ← backM (h+1) j
    tab (stageM L t s a S h v)

@[simp] theorem backM_val (h j : ℕ) :
    (backM L t s a S h j).val = back (program L t s) (oracle L a S) h j := by
  induction j generalizing h with
  | zero => simp only [backM,tab_val,val_charge,back]
  | succ j ih => simp only [backM,val_bind,ih,tab_val,stageM_val,back]

def backCost (s : ℕ) := tabCost (keys s) 2 + depth s * tabCost (keys s) (stageCost s)

variable {s t}
  (f : Limits (Fintype.card E) d s) (ht : Bounded t d) (hr : Rates t s)
include f ht hr

theorem backM_bound (h j : ℕ) (hj : h+j ≤ depth s) :
    Stored s (backM L t s a S h j).val ∧
    (backM L t s a S h j).time ≤ tabCost (keys s) 2 + j * tabCost (keys s) (stageCost s) := by
  induction j generalizing h with
  | zero =>
    simp only [backM,tab_val,val_charge,zero_mul,add_zero]
    exact ⟨stored_base f.pos,(tab_time (u := 2) (fun _ => le_rfl)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (keys_le f)) _)⟩
  | succ j ih =>
    obtain ⟨hv,htm⟩ := ih (h+1) (by omega)
    have hu (k) := stageM_bound L a S k f ht hr (show h+1 ≤ depth s by omega) hv
    rw [backM,time_bind,val_bind,tab_val,Nat.succ_mul j,← add_assoc]
    exact ⟨fun k => (hu k).1,Nat.add_le_add htm
      ((tab_time (fun k => (hu k).2)).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (keys_le f)) _))⟩

theorem backM_total :
    Stored s (backM L t s a S 0 (height (Fintype.card E) d s)).val ∧
    (backM L t s a S 0 (height (Fintype.card E) d s)).time ≤ backCost s := by
  have hh := Nat.le_of_succ_le (depth_le f)
  obtain ⟨hv,hc⟩ := backM_bound L a S f ht hr 0 _ ((zero_add _).le.trans hh)
  exact ⟨hv,hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _)⟩

#print axioms backM_val
#print axioms backM_total
end CriticalCounting.Threshold.Spin.Fast.Meter

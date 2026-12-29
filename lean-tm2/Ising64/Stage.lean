import Ising64.Update

/-! One complete array layer. Both iterations evaluate the same
normalized kernel at the current key and prefix length. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

variable {E : Type} [DecidableEq E] [Fintype E] [Address E] {d : ℕ} [NeZero d]
  (L : Layout E d) (t : E → ℚ) (s : ℕ) (a : Slot E) (S : Finset E) (h : ℕ)
  (v : Deck E d) (k : Key E d)

def stageM : TimeM (Mix (Slot E)) := do
  let g := kernel L a S k h
  let l ← cycleM s d g (earlierM L t v k) (rounds s)
  let r ← cycleM s d g (acrossM L t v k) (rounds s)
  chooseM k.2.2 l r

@[simp] theorem stageM_val :
    (stageM L t s a S h v k).val =
      step (program L t s) (oracle L a S h) v k := by
  have hx := cycleM_val (s := s) (d := d) (kernel L a S k h) (earlierM L t v k)
    (earlierM_val (s := s) L t v k) (rounds s)
  have hy := cycleM_val (s := s) (d := d) (kernel L a S k h) (acrossM L t v k)
    (acrossM_val (s := s) L t v k) (rounds s)
  have hg : matrix (kernel L a S k h) = oracle L a S h k :=
    funext fun x => funext fun y => kernel_val _ _ _ _ _ x y
  rw [stageM,val_bind,val_bind,hx,hy,chooseM_val,hg]
  rfl

def stageCost (s : ℕ) :=
  cycleCost s (earlierCost s) + (cycleCost s (acrossCost s) + chooseCost s)

variable {s t h v}
  (f : Limits (Fintype.card E) d s) (ht : Bounded t d) (hr : Rates t s)
include f ht hr

theorem stageM_bound (hh : h+1 ≤ depth s) (hv : Stored s v) :
    Profile (Fintype.card E) (2*breadth s) (space k*breadth s)
      (stageM L t s a S h v k).val ∧
    (stageM L t s a S h v k).time ≤ stageCost s := by
  have hg := tame_kernel L a S k f hh
  obtain ⟨pl,tl⟩ := cycleM_bound f hg (earlier_bound L k f ht hr hv) (rounds s)
  obtain ⟨pr,tr⟩ := cycleM_bound f hg (across_bound L k f ht hr hv) (rounds s)
  simp only [stageM,time_bind,val_bind,chooseM_val]
  exact ⟨stored_choice k pl pr,Nat.add_le_add tl
    (Nat.add_le_add tr (chooseM_time _ f pl pr))⟩

#print axioms stageM_val
#print axioms stageM_bound
end CriticalCounting.Threshold.Spin.Fast.Meter

import Ising64.Backward
import Ising64.Coordinate
import Ising64.Reconstruct

/-! Read the mixture at the root, then multiply by the stored
interaction to obtain the relative insertion factor. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset Slot CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture
open CriticalCounting.Walks.Cost

variable {E : Type} [DecidableEq E] [Fintype E] [Address E] {d : ℕ} [NeZero d]
  (L : Layout E d) (t : E → ℚ) (s : ℕ)

def outputM (a : Slot E) (S : Finset E) : TimeM ℚ := do
  let v ← backM L t s a S 0 (height (Fintype.card E) d s)
  let m ← poolM (fun i => v (start a i))
  answerM S (opp a) m

@[simp] theorem outputM_val (a : Slot E) (S : Finset E) :
    (outputM L t s a S).val = output (program L t s) a S s := by
  simp only [outputM,val_bind,backM_val,poolM_val,answerM_val]
  rfl

def estimateM (e : E) (S : Finset E) : TimeM ℚ := do
  let y ← outputM L t s (e,true) S
  let b ← TimeM.charge (t e) 2
  let r ← mulQ d b
  let w ← mulQ r y
  addQ 1 w

@[simp] theorem estimateM_val (e : E) (S : Finset E) :
    (estimateM L t s e S).val = estimate L t s e S := by
  simp only [estimateM,val_bind,outputM_val,val_charge,mulQ_val,addQ_val,estimate]

def outputCost (s : ℕ) := backCost s + (poolCost s + answerCost s)
def estimateBits (s : ℕ) := 2*(2+(10*grain s+10+answerBits s))+1
def estimateCost (s : ℕ) :=
  let z := scalar (estimateBits s)
  outputCost s + (2+(z+(z+z)))

variable {s t} (f : Limits (Fintype.card E) d s) (ht : Bounded t d) (hr : Rates t s)
include f ht hr

theorem output_bound (a : Slot E) (S : Finset E) :
    sizeQ (outputM L t s a S).val ≤ answerBits s ∧
    (outputM L t s a S).time ≤ outputCost s := by
  obtain ⟨hv,hb⟩ := backM_total L a S f ht hr
  have hd : (d*breadth s).size ≤ grain s :=
    (size_mul_le _ _).trans ((Nat.add_le_add_right
      (Nat.size_le_size f.block) _).trans (by unfold grain; omega))
  have hp := poolM_time f (hv.at_start a) hd
  have ha := answer_bound S (opp a) f (hv.pool f a)
  simp only [outputM,val_bind,time_bind,poolM_val]
  exact ⟨ha.1,Nat.add_le_add hb (Nat.add_le_add hp ha.2)⟩

theorem estimate_bound (e : E) (S : Finset E) :
    sizeQ (estimateM L t s e S).val ≤ estimateBits s ∧
    (estimateM L t s e S).time ≤ estimateCost s := by
  obtain ⟨ha,hc⟩ := output_bound L f ht hr (e,true) S
  have hu := take_bits f hr e
  have hd := nat_bits f (le_refl d)
  have hy := (hr e).trans (rate_bits s)
  have hw := sizeQ_mul_le ((d:ℚ)*t e) (outputM L t s (e,true) S).val
  have ho := sizeQ_one
  simp only [estimateM,time_bind,val_bind,time_charge,val_charge,mulQ_time,mulQ_val,
    addQ_time,addQ_val,estimateCost,estimateBits]
  constructor
  · exact (sizeQ_add_le _ _).trans (by omega)
  · exact Nat.add_le_add hc (Nat.add_le_add le_rfl
      (Nat.add_le_add (arithmetic (by omega) (by omega))
      (Nat.add_le_add (arithmetic (by omega) (by omega)) (arithmetic (by omega) (by omega)))))

#print axioms outputM_val
#print axioms estimateM_val
#print axioms estimate_bound
end CriticalCounting.Threshold.Spin.Fast.Meter

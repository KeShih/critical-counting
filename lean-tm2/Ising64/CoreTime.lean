import Ising64.Factor
import Ising64.Couplings
import Ising64.Rotation
import Ising64.Normalize
import Ising64.Scan

/-! Complete costed computation on the short input. The block size
is recomputed from the endpoints. Loop bounds are computed once,
in address words, then shared throughout the reconstruction. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Fast
open CriticalCounting.Threshold.Spin.Fast.Meter FPTASBoth.Ising.Uniform
open CriticalCounting.Walks.Cost

def parametersM (m d s : ℕ) : TimeM (ℕ × ℕ × ℕ × ℕ) := do
  let j ← TimeM.charge (80*s) 2
  let h ← TimeM.charge (m+d*j) 3
  let b ← TimeM.charge (1 <<< (84+s*14)) 4
  let w ← TimeM.charge (b*(s*s)) 3
  let k ← TimeM.charge (Nat.log 2 (16*d*w) + 1) 5
  TimeM.charge (j,h,w,k) 4

theorem parametersM_val (m d s : ℕ) :
    (parametersM m d s).val = (Fast.rounds s,Fast.height m d s,breadth s,levels d (breadth s)) := by
  simp only [parametersM,val_bind,val_charge,Nat.shiftLeft_eq,one_mul,pow_add,pow_mul,
    Fast.rounds,Fast.height,breadth,unitSize,pow_two,levels]

def atDegreeM (x : Input) (s d : ℕ) [NeZero d] : TimeM ℚ := do
  let _ ← parametersM x.2.1.length d s
  let a ← pack x.2.1
  let L ← rotateM (siteOf a) d
  let t ← ratesM a
  normalizedM L t s

def withBlock (x : Input) (s d : ℕ) : TimeM ℚ :=
  if hd : d = 0 then TimeM.charge 1 1 else
    letI : NeZero d := ⟨hd⟩
    atDegreeM x s d

theorem withBlock_eq (x : Input) (s : ℕ) :
    withBlock x s (block x) = atDegreeM x s (block x) := by
  unfold withBlock
  rw [dite_eq_right (NeZero.ne (block x))]

def innerM (x : Input) (s : ℕ) : TimeM ℚ := do
  let d ← blockM x
  let y ← withBlock x s d
  let z ← factorM x
  mulQ z y

@[simp] theorem innerM_val (x : Input) :
    (innerM x (scale x.1 x.2.2)).val = core x := by
  simp only [innerM,val_bind,blockM_val,withBlock_eq,atDegreeM,ratesM_val,siteOf_pack,
    rotateM_val,normalizedM_val,factorM_val,mulQ_val,core,layout]

def builtCost (s : ℕ) :=
  21 + (2*labels s+1 + (rotateCost s + (ratesCost s + normCost s)))
def resultBits (s : ℕ) := factorBits s + normBits s
def innerCost (s : ℕ) :=
  blockCost s + (builtCost s + (factorCost s + (resultBits s+1)^2))

variable {s : ℕ} {x : Input} (h : Dimensions x s)
  (ht : Bounded (interaction x) (block x))
include h ht

theorem built_bound :
    sizeQ (atDegreeM x s (block x)).val ≤ normBits s ∧
    (atDegreeM x s (block x)).time ≤ builtCost s := by
  have hv := h.rates
  have hn := normalizedM_bound (layout x) h.fit ht hv.1
  have hr := rotateM_time (siteOf (pack x.2.1).val) h.fit
  have hm := h.fit.edges
  have ht' : (parametersM x.2.1.length (block x) s).time = 21 := rfl
  simp only [atDegreeM,time_bind,val_bind,ht',pack_time,ratesM_val,rotateM_val,builtCost]
  rw [siteOf_pack] at hr ⊢
  exact ⟨hn.1,Nat.add_le_add le_rfl (Nat.add_le_add (by omega)
    (Nat.add_le_add hr (Nat.add_le_add hv.2 hn.2)))⟩

theorem innerM_bound :
    sizeQ (innerM x s).val ≤ resultBits s ∧ (innerM x s).time ≤ innerCost s := by
  have ha := built_bound h ht
  have hf := factor_bound h
  have hm := Nat.add_le_add hf.1 ha.1
  simp only [innerM,time_bind,val_bind,blockM_val,withBlock_eq,mulQ_val,mulQ_time,innerCost]
  exact ⟨(sizeQ_mul_le _ _).trans hm,Nat.add_le_add (blockM_time h)
    (Nat.add_le_add ha.2 (Nat.add_le_add hf.2 (Nat.pow_le_pow_left
      (Nat.add_le_add_right hm 1) 2)))⟩

#print axioms innerM_val
#print axioms innerM_bound
end FPTASBoth.Ising.Explicit

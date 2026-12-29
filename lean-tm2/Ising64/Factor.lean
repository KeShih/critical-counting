import Ising64.Degrees
import Ising64.Multiply
import Ising64.Center

/-! Account for the prefactor from the high-temperature expansion. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Threshold.Spin.Fast CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Walks.Cost

def edgeFactorM (r : Row) : TimeM ℚ := do
  let a ← addQ r.2.2 1
  divQ a 2

def factorM (x : Input) : TimeM ℚ := do
  let a ← powQ 2 x.1
  let b ← multiply edgeFactorM x.2.1
  mulQ a b

@[simp] theorem factorM_val (x : Input) : (factorM x).val = factor x := by
  simp only [factorM,val_bind,powQ_val,multiply_val,edgeFactorM,addQ_val,divQ_val,mulQ_val,factor]

def edgeCost (s : ℕ) := scalar s + scalar s
def powBits (s : ℕ) := unitSize s*3+2
def powCost (s : ℕ) := unitSize s*((unitSize s+1)*3+3)^2
def factorBits (s : ℕ) := powBits s + multBits (labels s) (rateBits s)
def factorCost (s : ℕ) :=
  powCost s + (multCost (labels s) (rateBits s) (edgeCost s) + (factorBits s+1)^2)

theorem edgeFactor_bound {r : Row} {s : ℕ} (hr : sizeQ r.2.2 ≤ 4*s+24) :
    sizeQ (edgeFactorM r).val ≤ rateBits s ∧ (edgeFactorM r).time ≤ edgeCost s := by
  have h₁ := sizeQ_one
  have h₂ : sizeQ 2 = 3 := by decide
  have hx := sizeQ_add_le r.2.2 1
  simp only [edgeFactorM,val_bind,time_bind,addQ_time,addQ_val,divQ_time,divQ_val,
    rateBits,edgeCost]
  exact ⟨(sizeQ_div_le _ _).trans (by omega),
    Nat.add_le_add (arithmetic (by omega) (by omega)) (arithmetic (by omega) (by omega))⟩

theorem factor_bound {x : Input} {s : ℕ} (h : Dimensions x s) :
    sizeQ (factorM x).val ≤ factorBits s ∧ (factorM x).time ≤ factorCost s := by
  obtain ⟨hb,hc⟩ := multiply_bound (f := edgeFactorM) h.fit.edges
    (fun _ hr => edgeFactor_bound (h.small _ hr))
  have hn := h.vertices
  have h₂ : sizeQ 2 = 3 := by decide
  have hp := sizeQ_pow_le 2 x.1
  have ht := powQ_time 2 x.1
  rw [h₂] at hp ht
  have hw := Nat.add_le_add (hp.trans (by unfold powBits; omega : x.1*3+2 ≤ powBits s)) hb
  simp only [factorM,val_bind,time_bind,mulQ_val,mulQ_time,powQ_val]
  exact ⟨(sizeQ_mul_le _ _).trans hw,Nat.add_le_add (ht.trans (by unfold powCost; gcongr))
    (Nat.add_le_add hc (Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) 2))⟩

#print axioms factorM_val
#print axioms factor_bound
end FPTASBoth.Ising.Explicit

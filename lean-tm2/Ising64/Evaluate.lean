import Ising64.CoreTime
import Ising64.Decode

/-! A single costed program on a list of binary edge records.

The long fields are accessed sequentially. The second phase has only
short inputs. A uniform surcharge pays for logarithmic length addresses,
including the multiplications and divisions used for product indices.
The number of steps is used only for accounting, never as program data. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Fast
open CriticalCounting.Threshold.Spin.Fast.Meter FPTASBoth.Ising.Uniform

def emitM (y : ℚ) := TimeM.charge y (2*sizeQ y+3)

def finishM (n q : ℕ) (u : List Frame) : TimeM ℚ := do
  let s ← scaleM n q
  let rows ← mapL decodeM u
  let y ← innerM (n,rows,q) s
  emitM y

def finishCost (s : ℕ) :=
  scaleCost s + (decodeRowsCost s + (innerCost s + (2*resultBits s+3)))

def capacity (s t : ℕ) :=
  t + keys s + depth s + candidates s + treeSize s + unitSize s + 16
def tariff (s t : ℕ) := (t+1)*((capacity s t).size+1)^2
def addressed {α : Type} (s : ℕ) (m : TimeM α) : TimeM α := ⟨m.val,tariff s m.time⟩
def charged (n : ℕ) (rows : List Row) (ε : ℚ) : TimeM ℚ := do
  let p ← scanM n rows ε
  addressed (scale n p.1) (finishM n p.1 p.2)

def workBound (s : ℕ) := scanCost s + tariff s (finishCost s)

theorem tariff_mono (s : ℕ) {t u : ℕ} (h : t ≤ u) : tariff s t ≤ tariff s u := by
  refine Nat.mul_le_mul (Nat.add_le_add_right h _) (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.size_le_size ?_) _) _)
  unfold capacity
  omega

theorem finishM_val (n : ℕ) (rows : List Row) (ε : ℚ) :
    (finishM n (precision ε) (rows.map (frame (scale n (precision ε))))).val =
      run n rows ε := by
  simp only [finishM,val_bind,scaleM_val,mapL_val,List.map_map,Function.comp_def,
    decodeM_val,emitM,val_charge,run,prepare]
  exact innerM_val _

theorem charged_val (n : ℕ) (rows : List Row) (ε : ℚ) :
    (charged n rows ε).val = run n rows ε := by
  simp only [charged,val_bind,scanM_val,addressed,finishM_val]

variable {n : ℕ} {rows : List Row} {ε : ℚ}

theorem finishM_time (hr : Regular rows) (hn : rows.length ≤ labels (scale n (precision ε)))
    (h : Dimensions (prepare n rows ε) (scale n (precision ε)))
    (ht : Bounded (interaction (prepare n rows ε)) (block (prepare n rows ε))) :
    (finishM n (precision ε) (rows.map (frame (scale n (precision ε))))).time ≤
      finishCost (scale n (precision ε)) := by
  have hi := innerM_bound h ht
  have hu := decoded hr hn
  simp only [finishM,time_bind,scaleM_val,hu.1,emitM,time_charge,finishCost]
  exact Nat.add_le_add (scaleM_time _ _) (Nat.add_le_add hu.2
    (Nat.add_le_add hi.2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi.1) _)))

theorem charged_time (hr : Regular rows)
    (h : Dimensions (prepare n rows ε) (scale n (precision ε)))
    (ht : Bounded (interaction (prepare n rows ε)) (block (prepare n rows ε))) :
    (charged n rows ε).time ≤ 8*inputBits n rows ε + workBound (scale n (precision ε)) := by
  have hn : rows.length ≤ labels (scale n (precision ε)) := by
    simpa only [prepare,List.length_map] using h.fit.edges
  simp only [charged,time_bind,scanM_val,addressed,workBound]
  rw [← add_assoc]
  exact Nat.add_le_add (scanM_time n rows ε hn) (tariff_mono _ (finishM_time hr hn h ht))

#print axioms charged_val
#print axioms charged_time
end FPTASBoth.Ising.Explicit

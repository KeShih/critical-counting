import Ising64.Accuracy
import Ising64.Memory
import Ising64.Sizes

/-! Sequential access to long binary input fields. The two arguments of
the weight are shifted by the same number of bits. The shifts discard
digits directly. No power of two of the original denominator length
is built. Only the short records reach the random access phase. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Threshold.Spin.Fast CriticalCounting.Threshold.Spin.Fast.Meter

structure Frame where
  left : ℕ
  right : ℕ
  a : ℕ
  b : ℕ
  slack : ℕ

def rowBits (r : Row) := r.1.size+r.2.1.size+sizeQ r.2.2+6
def inputBits (n : ℕ) (rows : List Row) (ε : ℚ) :=
  n.size+sizeQ ε+8+(rows.map rowBits).sum

def frame (s : ℕ) (r : Row) : Frame :=
  ⟨r.1,r.2.1,top s r.2.2,bottom s r.2.2,margin s r.2.2⟩

def recordM (s : ℕ) (r : Row) : TimeM Frame := do
  let x := r.2.2
  let k ← TimeM.charge (x.den.size-(s*2+10)) (2*(x.den.size+s*2+10)+1)
  let a ← TimeM.charge (x.num.natAbs >>> k) (2*x.num.natAbs.size+1)
  let b ← TimeM.charge (x.den >>> k) (2*x.den.size+1)
  TimeM.charge ⟨r.1,r.2.1,a,b,if k = 0 then 0 else 4⟩ (r.1.size+r.2.1.size+5)

@[simp] theorem recordM_val (s : ℕ) (r : Row) : (recordM s r).val = frame s r := by
  simp only [recordM,val_bind,val_charge,Nat.shiftRight_eq_div_pow,frame,
    top,bottom,margin,shift]
  rfl

theorem recordM_time (s : ℕ) (r : Row) :
    (recordM s r).time+1 ≤ 8*rowBits r+4*s := by
  simp only [recordM,time_bind,time_charge,rowBits,sizeQ]
  omega

def readQ (ε : ℚ) : TimeM ℕ := do
  let k ← TimeM.charge (ε.den.size-ε.num.natAbs.size) (2*sizeQ ε+2)
  TimeM.charge (8 <<< k) (k+4)

@[simp] theorem readQ_val (ε : ℚ) : (readQ ε).val = precision ε := by
  simp only [readQ,val_bind,val_charge,precision,Nat.shiftLeft_eq]

theorem readQ_time (ε : ℚ) : (readQ ε).time ≤ 3*sizeQ ε+6 := by
  simp only [readQ,time_bind,time_charge,val_charge,sizeQ]
  omega

def scaleM (n q : ℕ) : TimeM ℕ := do
  let a ← addN n 3
  let b ← addN q 1
  let p ← rect a b
  TimeM.charge p.size (p.size+1)

@[simp] theorem scaleM_val (n q : ℕ) : (scaleM n q).val = scale n q := by
  simp only [scaleM,val_bind,addN,val_charge,rect_val,scale]

theorem size_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

def scaleCost (s : ℕ) :=
  unitSize s+3+1 + (unitSize s+1+1 + (4*(unitSize s+1)*(unitSize s+1) + (s+1)))

theorem scaleM_time (n q : ℕ) : (scaleM n q).time ≤ scaleCost (scale n q) := by
  have h := unit_lower n q
  have hn := (Nat.le_mul_of_pos_right (n+3) (Nat.succ_pos q)).trans h
  have hq := (Nat.le_mul_of_pos_left (q+1) (by omega : 0 < n+3)).trans h
  have ha := (size_self _).trans hn
  have hb := (size_self _).trans hq
  have hc := size_self n
  have hd := size_self q
  have he := size_self 3
  have hf := size_self 1
  simp only [scaleM,time_bind,addN,val_charge,time_charge,sizeN,rect_time,rect_val,scaleCost]
  exact Nat.add_le_add (by omega) (Nat.add_le_add (by omega)
    (Nat.add_le_add (by gcongr) le_rfl))

def scanM (n : ℕ) (rows : List Row) (ε : ℚ) : TimeM (ℕ × List Frame) := do
  let v ← TimeM.charge n (n.size+1)
  let q ← readQ ε
  let s ← scaleM v q
  let u ← mapL (recordM s) rows
  TimeM.charge (q,u) 2

@[simp] theorem scanM_val (n : ℕ) (rows : List Row) (ε : ℚ) :
    (scanM n rows ε).val = (precision ε,rows.map (frame (scale n (precision ε)))) := by
  simp only [scanM,val_bind,val_charge,readQ_val,scaleM_val,mapL_val,recordM_val]

theorem rows_time (s : ℕ) (rows : List Row) :
    (mapL (recordM s) rows).time ≤ 8*(rows.map rowBits).sum + rows.length*(4*s)+1 := by
  induction rows with
  | nil => simp [mapL]
  | cons r l ih =>
    rw [mapL,time_bind,time_bind,time_charge,List.map_cons,List.sum_cons,
      List.length_cons,Nat.succ_mul l.length]
    have ht := recordM_time s r
    omega

def scanCost (s : ℕ) := scaleCost s + labels s * (4*s)

theorem scanM_time (n : ℕ) (rows : List Row) (ε : ℚ)
    (hl : rows.length ≤ labels (scale n (precision ε))) :
    (scanM n rows ε).time ≤ 8*inputBits n rows ε + scanCost (scale n (precision ε)) := by
  have hq := readQ_time ε
  have hs := scaleM_time n (precision ε)
  have hr := rows_time (scale n (precision ε)) rows
  have hh := Nat.mul_le_mul_right (4*scale n (precision ε)) hl
  simp only [scanM,time_bind,time_charge,val_charge,readQ_val,scaleM_val,inputBits,scanCost]
  omega

#print axioms scanM_val
#print axioms scanM_time
end FPTASBoth.Ising.Explicit

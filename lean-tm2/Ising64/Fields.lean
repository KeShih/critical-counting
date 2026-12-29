import Ising64.Binary

/-! The binary reader returns digit lists. Only short digit strings
are used as numbers. A sign bit is consumed but no sign comparisons
are required on positive weights or positive tolerances. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM

def number (bits : List Bool) : ℕ := bits.foldr Nat.bit 0

@[simp] theorem number_bits (x : ℕ) : number x.bits = x := by
  induction x using Nat.binaryRec' with
  | zero => simp [number]
  | bit b x h ih =>
    rw [Nat.bits_append_bit _ _ h,number,List.foldr_cons]
    rw [number] at ih
    rw [ih]

def fieldM : List Bool → TimeM (List Bool × List Bool)
  | true :: b :: tail => do
      let v ← fieldM tail
      TimeM.charge (b::v.1,v.2) 4
  | false :: tail => TimeM.charge ([],tail) 1
  | _ => TimeM.charge ([],[]) 1

theorem fieldM_consume (l rest : List Bool) :
    fieldM ((l.flatMap fun b => [true,b]) ++ false::rest) =
      TimeM.charge (l,rest) (4*l.length+1) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,
      fieldM,ih,List.length_cons]
    change TimeM.charge (b::l,rest) (4*l.length+1+4) = _
    congr 1

theorem fieldM_eq (x : ℕ) (rest : List Bool) :
    fieldM (field x ++ rest) = TimeM.charge (x.bits,rest) (4*x.size+1) := by
  rw [field,List.append_assoc,List.cons_append,List.nil_append,fieldM_consume,Nat.size_eq_bits_len]

def valueM (l : List Bool) : TimeM (List Bool × List Bool × List Bool) := do
  let a ← fieldM l.tail
  let b ← fieldM a.2
  TimeM.charge (a.1,b.1,b.2) 4

@[simp] theorem valueM_val (x : ℚ) (rest : List Bool) :
    (valueM (valueField x ++ rest)).val = (x.num.natAbs.bits,x.den.bits,rest) := by
  simp only [valueM,valueField,List.cons_append,List.tail_cons,List.append_assoc,
    val_bind,val_charge,fieldM_eq]

@[simp] theorem valueM_time (x : ℚ) (rest : List Bool) :
    (valueM (valueField x ++ rest)).time = 4*sizeQ x + 6 := by
  simp only [valueM,valueField,List.cons_append,List.tail_cons,List.append_assoc,
    time_bind,time_charge,val_charge,fieldM_eq,sizeQ]
  omega

def parseRowM (s : ℕ) (l : List Bool) : TimeM (Frame × List Bool) := do
  let i ← fieldM l.tail
  let j ← fieldM i.2
  let u ← valueM j.2
  let a := u.1
  let b := u.2.1
  let k ← TimeM.charge (b.length-(s*2+10)) (2*(b.length+s*2+10)+1)
  let x ← TimeM.charge (number (a.drop k)) (2*a.length+1)
  let y ← TimeM.charge (number (b.drop k)) (2*b.length+1)
  TimeM.charge (⟨number i.1,number j.1,x,y,if k = 0 then 0 else 4⟩,u.2.2)
    (i.1.length+j.1.length+7)

@[simp] theorem parseRowM_val (s : ℕ) (r : Row) (rest : List Bool) :
    (parseRowM s (edgeField r ++ rest)).val = (frame s r,rest) := by
  simp only [parseRowM,edgeField,List.cons_append,List.tail_cons,List.append_assoc,
    fieldM_eq,valueM_val,val_bind,val_charge,Nat.size_eq_bits_len,number_bits]
  rw [← shifts_drop,← shifts_drop,number_bits,number_bits]
  simp only [Nat.shiftRight_eq_div_pow,frame,top,bottom,shift,margin]
  rfl

theorem parseRowM_time (s : ℕ) (r : Row) (rest : List Bool) :
    (parseRowM s (edgeField r ++ rest)).time ≤ (recordM s r).time + 4*rowBits r := by
  simp only [parseRowM,edgeField,List.cons_append,List.tail_cons,List.append_assoc,
    fieldM_eq,valueM_val,valueM_time,time_bind,time_charge,val_charge,
    Nat.size_eq_bits_len,recordM,sizeQ,rowBits]
  omega

#print axioms parseRowM_val
#print axioms parseRowM_time
end FPTASBoth.Ising.Explicit

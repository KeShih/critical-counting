import Ising64.Fields

/-! Run the sequential reader on bits. The input length is a simple
upper bound on the number of records, including when the input is empty. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM

def edgesTape (rows : List Row) := rows.flatMap edgeField ++ [false]

theorem edgesTape_cons (r : Row) (rows : List Row) :
    edgesTape (r::rows) = edgeField r ++ edgesTape rows := by
  rw [edgesTape,List.flatMap_cons,List.append_assoc,edgesTape]

def parseRowsM (s : ℕ) : ℕ → List Bool → TimeM (List Frame)
  | 0,_ => TimeM.charge [] 1
  | k+1,true::l => do
    let u ← parseRowM s (true::l)
    let v ← parseRowsM s k u.2
    TimeM.charge (u.1::v) 2
  | _+1,_ => TimeM.charge [] 1

theorem parseRowsM_cons (s k : ℕ) (r : Row) (rows : List Row) :
    parseRowsM s (k+1) (edgesTape (r::rows)) = (do
      let u ← parseRowM s (edgeField r ++ edgesTape rows)
      let v ← parseRowsM s k u.2
      TimeM.charge (u.1::v) 2) := by
  rw [edgesTape_cons]
  rfl

theorem parseRowsM_bound (s : ℕ) (rows : List Row) (k : ℕ) (hk : rows.length ≤ k) :
    (parseRowsM s k (edgesTape rows)).val = rows.map (frame s) ∧
    (parseRowsM s k (edgesTape rows)).time ≤
      (mapL (recordM s) rows).time + 5*(rows.map rowBits).sum := by
  induction rows generalizing k with
  | nil =>
    cases k <;> simp [edgesTape,parseRowsM,mapL]
  | cons r l ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hh := ih k (by simpa using hk)
      have hc := parseRowM_time s r (edgesTape l)
      have hp : 1 ≤ rowBits r := by unfold rowBits; omega
      simp only [parseRowsM_cons,time_bind,val_bind,time_charge,val_charge,parseRowM_val,
        hh.1,mapL,List.map_cons,List.sum_cons]
      exact ⟨trivial,by omega⟩

theorem enough (n : ℕ) (rows : List Row) (ε : ℚ) : rows.length ≤ (tape n rows ε).length := by
  have h : rows.length ≤ (rows.map rowBits).sum := by
    induction rows with
    | nil => simp
    | cons r l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      unfold rowBits at *
      omega
  have hr := h.trans (rows_length rows).1
  simp only [tape,List.length_append]
  omega

def parseM (l : List Bool) : TimeM (ℕ × ℕ × List Frame) := do
  let fuel ← TimeM.charge l.length (2*l.length+1)
  let h ← fieldM l
  let n ← TimeM.charge (number h.1) (h.1.length+1)
  let e ← valueM h.2
  let b := e.2.1.length
  let a := e.1.length
  let k ← TimeM.charge (b-a) (2*(a+b)+2)
  let q ← TimeM.charge (8 <<< k) (k+4)
  let s ← scaleM n q
  let u ← parseRowsM s fuel e.2.2
  TimeM.charge (n,q,u) 3

theorem tape_eq (n : ℕ) (rows : List Row) (ε : ℚ) :
    tape n rows ε = field n ++ (valueField ε ++ edgesTape rows) := by
  simp only [tape,edgesTape,List.append_assoc]

theorem header_eq (n : ℕ) (rows : List Row) (ε : ℚ) :
    fieldM (tape n rows ε) =
      TimeM.charge (n.bits,valueField ε ++ edgesTape rows) (4*n.size+1) := by
  rw [tape_eq,fieldM_eq]

theorem parseM_val (n : ℕ) (rows : List Row) (ε : ℚ) :
    (parseM (tape n rows ε)).val =
      (n,precision ε,rows.map (frame (scale n (precision ε)))) := by
  have hu := (parseRowsM_bound (scale n (precision ε)) rows _ (enough n rows ε)).1
  simp only [parseM,val_bind,val_charge,header_eq,number_bits,valueM_val,Nat.size_eq_bits_len,
    Nat.shiftLeft_eq,scaleM_val]
  exact congrArg (fun u => (n,precision ε,u)) hu

theorem parseM_time (n : ℕ) (rows : List Row) (ε : ℚ) :
    (parseM (tape n rows ε)).time ≤
      (scanM n rows ε).time + 10*inputBits n rows ε := by
  have hu := (parseRowsM_bound (scale n (precision ε)) rows _ (enough n rows ε)).2
  have hb := (input_length n rows ε).2
  simp only [parseM,time_bind,time_charge,val_charge,header_eq,number_bits,
    valueM_time,valueM_val,Nat.size_eq_bits_len,Nat.shiftLeft_eq,scaleM_val,scanM,readQ_val]
  simp only [readQ,time_bind,time_charge,val_charge,sizeQ,precision,inputBits] at *
  omega

#print axioms parseM_val
#print axioms parseM_time
end FPTASBoth.Ising.Explicit

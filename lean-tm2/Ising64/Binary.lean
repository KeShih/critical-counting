import Ising64.Scan

/-! Relation to a binary tape. A field is a sequence of pairs (one, digit)
followed by a zero. A row starts with one and the list ends with zero.
The sign precedes a rational's two fields. On a valid input the tolerance
and edge weights are positive. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Ising.Cost

def field (n : ℕ) := (n.bits.flatMap fun b => [true,b]) ++ [false]
def valueField (q : ℚ) :=
  decide (q < 0) :: (field q.num.natAbs ++ field q.den)
def edgeField (r : Row) :=
  true :: (field r.1 ++ field r.2.1 ++ valueField r.2.2)
def tape (n : ℕ) (rows : List Row) (ε : ℚ) :=
  field n ++ valueField ε ++ rows.flatMap edgeField ++ [false]

theorem shifts_drop (n k : ℕ) : (n >>> k).bits = n.bits.drop k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.shiftRight_succ,← Nat.div2_val,Nat.div2_bits_eq_tail,ih,List.drop_add_one_eq_tail_drop]

theorem record_digits (s : ℕ) (r : Row) :
    let k := r.2.2.den.bits.length - (s*2+10)
    (recordM s r).val.a.bits = r.2.2.num.natAbs.bits.drop k ∧
    (recordM s r).val.b.bits = r.2.2.den.bits.drop k := by
  simp only [recordM_val,frame,top,bottom,shift,← Nat.shiftRight_eq_div_pow,shifts_drop,
    Nat.size_eq_bits_len,and_self]

theorem field_length (n : ℕ) : (field n).length = 2*n.size+1 := by
  have aux : ∀ l : List Bool, (l.flatMap fun b => [true,b]).length = 2*l.length := by
    intro l
    induction l <;> simp_all; omega
  rw [field,List.length_append,aux,Nat.size_eq_bits_len]
  rfl

theorem value_length (q : ℚ) : (valueField q).length = 2*sizeQ q+3 := by
  simp only [valueField,List.length_cons,List.length_append,field_length,sizeQ]
  omega

theorem row_length (r : Row) :
    rowBits r ≤ (edgeField r).length ∧ (edgeField r).length ≤ 2*rowBits r := by
  simp only [edgeField,List.length_cons,List.length_append,field_length,value_length,rowBits]
  omega

theorem rows_length (u : List Row) :
    (u.map rowBits).sum ≤ (u.flatMap edgeField).length ∧
    (u.flatMap edgeField).length ≤ 2*(u.map rowBits).sum := by
  induction u with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    have hr := row_length r
    omega

theorem input_length (n : ℕ) (rows : List Row) (ε : ℚ) :
    inputBits n rows ε ≤ (tape n rows ε).length + 3 ∧
    (tape n rows ε).length ≤ 2*inputBits n rows ε := by
  have hr := rows_length rows
  simp only [tape,List.length_append,field_length,value_length,List.length_cons,
    List.length_nil,inputBits]
  omega

#print axioms record_digits
#print axioms input_length
end FPTASBoth.Ising.Explicit

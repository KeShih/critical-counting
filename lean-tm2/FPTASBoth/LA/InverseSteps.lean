import FPTASBoth.LA.LDL
import CriticalCounting.Walks.SolveCost

/-! Exact elimination for KLA.solveQ on lists. A live frame starts with
the right-hand side, followed by the coefficient rows. On return a single
row holds the partial solution. Consequently both passes can use the same
stack encoding, without a dimension tag or an index hidden in the input.

The zero-pivot case is implemented by division in ℚ. With a zero divisor
both updates reduce to deletion and the back-substituted coordinate is zero.
All nonzero pivots are used, including negative ones. -/

open Turing.MultiTapeTM
open CriticalCounting.Walks.Solve (solve solve_succ_of_eq solve_succ_of_ne
  schur schurRhs backVal)
open CritFPTAS.KLA (solveQM solveQM_val)

namespace FPTASBoth.LA

namespace Elim

open LDL (Stack Square)

def rhs (A : Mat) (y : Vec) : Vec :=
  tab (LDL.depth A) fun i =>
    readV y (i+1) - readM A (i+1) 0 / LDL.pivot A * readV y 0

def back (A : Mat) (y x : Vec) : ℚ :=
  (readV y 0 - pivotDot A x) / LDL.pivot A

def top (s : Stack) : Mat := s.getD 0 []
def firstRow (s : Stack) : Vec := row (top s) 0

def down (s : Stack) : Stack :=
  let A := (top s).tail
  (rhs A (firstRow s) :: LDL.reduce A) :: s

def up (s : Stack) : Stack :=
  let A := (top s.tail).tail
  let y := firstRow s.tail
  let x := firstRow s
  [back A y x :: x] :: s.tail.tail

def descend (n : ℕ) (A : Mat) (y : Vec) (t : Stack) : Stack :=
  down^[n] ((y :: A) :: t)

def sweep (n : ℕ) (A : Mat) (y : Vec) (t : Stack) : Stack :=
  up^[n] (descend n A y t)

def pad (A : Mat) (y : Vec) : Vec := tab A.length (readV y)

variable {n : ℕ}

theorem schur_zero (A : Square (n+1)) (hp : A 0 0 = 0) :
    schur A = A.submatrix Fin.succ Fin.succ := by
  funext i j
  simp [schur,hp]

theorem rhs_zero (A : Square (n+1)) (y : Fin (n+1) → ℚ) (hp : A 0 0 = 0) :
    schurRhs A y = fun i => y i.succ := by
  funext i
  simp [schurRhs,hp]

theorem solve_step (A : Square (n+1)) (y : Fin (n+1) → ℚ) :
    solve (n+1) A y =
      Fin.cons (backVal A y (solve n (schur A) (schurRhs A y)))
        (solve n (schur A) (schurRhs A y)) := by
  by_cases hp : A 0 0 = 0
  · rw [solve_succ_of_eq A y hp,schur_zero A hp,rhs_zero A y hp]
    simp [backVal,hp]
  · exact solve_succ_of_ne A y hp

theorem rhs_eq (A : Square (n+1)) (y : Fin (n+1) → ℚ) :
    rhs (mat A) (vec y) = vec (schurRhs A y) := by
  simp only [rhs,LDL.depth_eq,tab_eq,readV_succ,readM_succ_zero,LDL.pivot_eq,
    readV_zero]
  rfl

theorem back_eq (A : Square (n+1)) (y : Fin (n+1) → ℚ) (x : Fin n → ℚ) :
    back (mat A) (vec y) (vec x) = backVal A y x := by
  rw [back,readV_zero,pivotDot_eq,LDL.pivot_eq,backVal]

theorem descend_succ (k : ℕ) (A : Square (n+1)) (y : Fin (n+1) → ℚ) (t : Stack) :
    descend (k+1) (mat A) (vec y) t =
      descend k (mat (schur A)) (vec (schurRhs A y)) ((vec y :: mat A) :: t) := by
  unfold descend
  rw [Function.iterate_succ_apply]
  change down^[k] ((rhs (mat A) (vec y) :: LDL.reduce (mat A)) :: (vec y :: mat A) :: t) = _
  rw [rhs_eq,LDL.reduce_eq]

theorem pop (A : Mat) (y x : Vec) (t : Stack) :
    up ([x] :: (y :: A) :: t) = [back A y x :: x] :: t := rfl

/-- Two length-n passes compute exactly the solution in Solve.lean. -/
theorem sweep_eq (A : Square n) (y : Fin n → ℚ) (t : Stack) :
    sweep n (mat A) (vec y) t = [vec (solve n A y)] :: t := by
  induction n generalizing t with
  | zero => simp [sweep,descend,mat,vec]
  | succ n ih =>
    have he := ih (schur A) (schurRhs A y) ((vec y :: mat A) :: t)
    unfold sweep at he
    rw [sweep,descend_succ,Function.iterate_succ_apply',he,pop,back_eq,vec_cons,solve_step]

theorem pad_eq (A : Square n) (y : Fin n → ℚ) :
    pad (mat A) (vec y) = vec y := by
  simp only [pad,length_mat,tab_eq,readV_eq] <;> rfl

end Elim

/-- Pad the right-hand side and pad or truncate rows to the input height
before elimination. This also specifies a total function on ragged inputs. -/
def solveLinear (A : Mat) (y : Vec) : Vec :=
  Elim.firstRow (Elim.sweep A.length (LDL.square A) (Elim.pad A y) [])

variable {n : ℕ}

theorem solveLinear_eq (A : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) :
    solveLinear (mat A) (vec y) = vec (CritFPTAS.KLA.solveQ n A y) := by
  rw [solveLinear,length_mat,LDL.square_eq,Elim.pad_eq,Elim.sweep_eq] <;> rfl

theorem solveLinear_val (A : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) :
    solveLinear (mat A) (vec y) = vec (solveQM n A y).val := by
  rw [solveQM_val,solveLinear_eq]

def inverseColumns (A : Mat) : Mat :=
  (List.range A.length).map fun j => solveLinear A (unitVec A.length j)

/-- The mirror solves against each unit vector and transposes the table. -/
def inverse (A : Mat) : Mat := transpose A.length (inverseColumns A)

theorem inverseColumns_eq (A : Matrix (Fin n) (Fin n) ℚ) :
    inverseColumns (mat A) = mat (m := n) (n := n)
      (fun j => CritFPTAS.KLA.solveQ n A (CritFPTAS.KLA.unitQ n j)) := by
  rw [inverseColumns,length_mat,range_eq]
  simp only [unitVec_eq,solveLinear_eq] <;> rfl

theorem inverse_eq (A : Matrix (Fin n) (Fin n) ℚ) :
    inverse (mat A) = mat (CritFPTAS.KLA.invQ n A) := by
  rw [inverse,length_mat,inverseColumns_eq]
  exact transpose_eq (m := n) (n := n)
    (fun j => CritFPTAS.KLA.solveQ n A (CritFPTAS.KLA.unitQ n j))

theorem inverse_val (A : Matrix (Fin n) (Fin n) ℚ) :
    inverse (mat A) = mat (CritFPTAS.KLA.invQM n A).val := by
  rw [CritFPTAS.KLA.invQM_val,inverse_eq]

#print axioms Elim.solve_step
#print axioms Elim.sweep_eq
#print axioms solveLinear_val
#print axioms inverse_eq
#print axioms inverse_val

end FPTASBoth.LA

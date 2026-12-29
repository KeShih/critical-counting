import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-! Raw rational vectors and matrices, in row order.

A missing row is empty and a missing scalar reads as zero. Operations use the
left input's shape, except that transpose receives the input column count and
multiplication receives the output column count explicitly. This preserves the
dimension of a rectangular matrix even when the shared dimension vanishes.
The shape assumptions appear only in the correctness lemmas. -/

open scoped Matrix

namespace FPTASBoth.LA

abbrev Vec := List ℚ
abbrev Mat := List Vec

variable {m n p : ℕ}

def vec (x : Fin n → ℚ) : Vec := List.ofFn x
def mat (A : Matrix (Fin m) (Fin n) ℚ) : Mat := List.ofFn fun i => vec (A i)

def readV (x : Vec) (i : ℕ) : ℚ := x.getD i 0
def row (A : Mat) (i : ℕ) : Vec := A.getD i []
def readM (A : Mat) (i j : ℕ) : ℚ := readV (row A i) j

def tab (n : ℕ) (f : ℕ → ℚ) : Vec := (List.range n).map f
def sumQ (n : ℕ) (f : ℕ → ℚ) : ℚ := (tab n f).sum

def tabMat (m n : ℕ) (f : ℕ → ℕ → ℚ) : Mat := (List.range m).map fun i => tab n (f i)

/-- Entrywise computation on the shape of an existing array. -/
def tabLike (A : Mat) (f : ℕ → ℕ → ℚ) : Mat :=
  (List.range A.length).map fun i => tab (row A i).length (f i)

def zeroVec (n : ℕ) : Vec := tab n fun _ => 0
def zeroMat (m n : ℕ) : Mat := tabMat m n fun _ _ => 0
def unitVec (n j : ℕ) : Vec := tab n fun i => if decide (i = j) then 1 else 0
def ident (n : ℕ) : Mat := tabMat n n fun i j => if decide (i = j) then 1 else 0

def col (A : Mat) (j : ℕ) : Vec := tab A.length fun i => readM A i j
def transpose (n : ℕ) (A : Mat) : Mat := tabMat n A.length fun i j => readM A j i
def addVec (x y : Vec) : Vec := tab x.length fun i => readV x i + readV y i
def subVec (x y : Vec) : Vec := tab x.length fun i => readV x i - readV y i
def scaleVec (c : ℚ) (x : Vec) : Vec := tab x.length fun i => c * readV x i

def add (A B : Mat) : Mat := tabLike A fun i j => readM A i j + readM B i j
def sub (A B : Mat) : Mat := tabLike A fun i j => readM A i j - readM B i j
def scale (c : ℚ) (A : Mat) : Mat := tabLike A fun i j => c * readM A i j

def dot (x y : Vec) : ℚ := sumQ x.length fun i => readV x i * readV y i
def outer (x y : Vec) : Mat := tabMat x.length y.length fun i j => readV x i * readV y j
def mulVec (A : Mat) (x : Vec) : Vec := tab A.length fun i => dot (row A i) x
def mul (p : ℕ) (A B : Mat) : Mat := tabMat A.length p fun i j => dot (row A i) (col B j)

@[simp] theorem length_vec (x : Fin n → ℚ) : (vec x).length = n := by simp [vec]

@[simp] theorem length_mat (A : Matrix (Fin m) (Fin n) ℚ) : (mat A).length = m := by
  simp [mat]

theorem readV_eq (x : Fin n → ℚ) (i : Fin n) : readV (vec x) i.val = x i := by
  have hi : i.val < (vec x).length := by simpa only [length_vec] using i.isLt
  rw [readV,List.getD_eq_getElem _ _ hi]
  simp [vec]

theorem row_eq (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    row (mat A) i.val = vec (A i) := by
  have hi : i.val < (mat A).length := by simpa only [length_mat] using i.isLt
  rw [row,List.getD_eq_getElem _ _ hi]
  simp [mat]

theorem row_zero (A : Matrix (Fin (m + 1)) (Fin n) ℚ) :
    row (mat A) 0 = vec (A 0) := row_eq A 0

theorem readV_zero (x : Fin (n + 1) → ℚ) : readV (vec x) 0 = x 0 := readV_eq x 0

theorem readV_succ (x : Fin (n + 1) → ℚ) (i : Fin n) :
    readV (vec x) (i.val + 1) = x i.succ := readV_eq x i.succ

theorem vec_cons (a : ℚ) (x : Fin n → ℚ) :
    a :: vec x = vec (Fin.cons a x : Fin (n + 1) → ℚ) := by
  simp only [vec,List.ofFn_succ,Fin.tail,Fin.cons_zero,Fin.cons_succ] <;> rfl

theorem vec_tail (x : Fin (n + 1) → ℚ) :
    (vec x).tail = vec (fun i : Fin n => x i.succ) := by
  simp only [vec,List.ofFn_succ,List.tail_cons] <;> rfl

theorem readM_eq (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    readM (mat A) i.val j.val = A i j := by
  rw [readM,row_eq,readV_eq]

theorem readM_zero (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    readM (mat A) 0 0 = A 0 0 := readM_eq A 0 0

theorem readM_zero_succ (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (j : Fin n) :
    readM (mat A) 0 (j.val + 1) = A 0 j.succ := readM_eq A 0 j.succ

theorem readM_succ_zero (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (i : Fin m) :
    readM (mat A) (i.val + 1) 0 = A i.succ 0 := readM_eq A i.succ 0

theorem readM_succ (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (i : Fin m) (j : Fin n) :
    readM (mat A) (i.val + 1) (j.val + 1) = A i.succ j.succ := readM_eq A i.succ j.succ

theorem range_eq {B : Type} (n : ℕ) (f : ℕ → B) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp
  · intros
    simp

theorem tab_eq (n : ℕ) (f : ℕ → ℚ) : tab n f = vec (fun i : Fin n => f i.val) :=
  range_eq n f

theorem sumQ_eq (n : ℕ) (f : ℕ → ℚ) : sumQ n f = ∑ i : Fin n, f i.val := by
  rw [sumQ,tab_eq,vec,Fin.sum_ofFn]

theorem tabMat_eq (m n : ℕ) (f : ℕ → ℕ → ℚ) :
    tabMat m n f = mat (m := m) (n := n) (fun i j => f i.val j.val) := by
  rw [tabMat,range_eq]
  simp only [tab_eq,mat]

theorem tabLike_eq (A : Matrix (Fin m) (Fin n) ℚ) (f : ℕ → ℕ → ℚ) :
    tabLike (mat A) f = mat (m := m) (n := n) (fun i j => f i.val j.val) := by
  rw [tabLike,length_mat,range_eq]
  simp only [row_eq,length_vec,tab_eq] <;> rfl

theorem zeroVec_eq (n : ℕ) : zeroVec n = vec (0 : Fin n → ℚ) := tab_eq n (fun _ => 0)

theorem zeroMat_eq (m n : ℕ) : zeroMat m n = mat (0 : Matrix (Fin m) (Fin n) ℚ) :=
  tabMat_eq m n (fun _ _ => 0)

theorem unitVec_eq (j : Fin n) :
    unitVec n j.val = vec (fun i : Fin n => if i.val = j.val then 1 else 0) := by
  simp only [unitVec,tab_eq,decide_eq_true_eq]

theorem ident_eq (n : ℕ) : ident n = mat (1 : Matrix (Fin n) (Fin n) ℚ) := by
  rw [ident,tabMat_eq]
  apply congrArg (mat (m := n) (n := n))
  funext i j
  simp only [decide_eq_true_eq,Matrix.one_apply,Fin.ext_iff]

theorem col_eq (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) :
    col (mat A) j.val = vec (fun i => A i j) := by
  simp only [col,length_mat,tab_eq,readM_eq]

theorem transpose_eq (A : Matrix (Fin m) (Fin n) ℚ) :
    transpose n (mat A) = mat (Aᵀ) := by
  simp only [transpose,length_mat,tabMat_eq,readM_eq] <;> rfl

theorem addVec_eq (x y : Fin n → ℚ) : addVec (vec x) (vec y) = vec (x + y) := by
  simp only [addVec,length_vec,tab_eq,readV_eq] <;> rfl

theorem subVec_eq (x y : Fin n → ℚ) : subVec (vec x) (vec y) = vec (x - y) := by
  simp only [subVec,length_vec,tab_eq,readV_eq] <;> rfl

theorem scaleVec_eq (c : ℚ) (x : Fin n → ℚ) : scaleVec c (vec x) = vec (c • x) := by
  simp only [scaleVec,length_vec,tab_eq,readV_eq] <;> rfl

theorem add_eq (A B : Matrix (Fin m) (Fin n) ℚ) : add (mat A) (mat B) = mat (A + B) := by
  simp only [add,tabLike_eq,readM_eq] <;> rfl

theorem sub_eq (A B : Matrix (Fin m) (Fin n) ℚ) : sub (mat A) (mat B) = mat (A - B) := by
  simp only [sub,tabLike_eq,readM_eq] <;> rfl

theorem scale_eq (c : ℚ) (A : Matrix (Fin m) (Fin n) ℚ) :
    scale c (mat A) = mat (c • A) := by
  simp only [scale,tabLike_eq,readM_eq] <;> rfl

theorem dot_eq (x y : Fin n → ℚ) : dot (vec x) (vec y) = ∑ i, x i * y i := by
  simp only [dot,length_vec,sumQ_eq,readV_eq]

theorem outer_eq (x : Fin m → ℚ) (y : Fin n → ℚ) :
    outer (vec x) (vec y) = mat (m := m) (n := n) (fun i j => x i * y j) := by
  simp only [outer,length_vec,tabMat_eq,readV_eq]

theorem mulVec_eq (A : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → ℚ) :
    mulVec (mat A) (vec x) = vec (A *ᵥ x) := by
  simp only [mulVec,length_mat,tab_eq,row_eq,dot_eq,Matrix.mulVec,dotProduct] <;> rfl

theorem mul_eq (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin n) (Fin p) ℚ) :
    mul p (mat A) (mat B) = mat (A * B) := by
  rw [mul,length_mat,tabMat_eq]
  apply congrArg (mat (m := m) (n := p))
  funext i j
  rw [row_eq,col_eq,dot_eq,Matrix.mul_apply]

#print axioms transpose_eq
#print axioms dot_eq
#print axioms mulVec_eq
#print axioms mul_eq

end FPTASBoth.LA

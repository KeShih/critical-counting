import FPTASBoth.LA.Mirror
import CritFPTAS.klakitDefsLA
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Function.Iterate

/-! A two-pass implementation of KLA.ldlQ on ordinary lists of rationals.

Each downward step pushes the entire current matrix. A negative pivot sends
the rest of the descent to the empty matrix. On a zero pivot division by
zero makes the Schur update exactly the trailing submatrix. Even when a
nonzero off-diagonal entry will stop LDL, that submatrix satisfies LDLInv.
The upward step gives the original stopping cases priority over the value
from the next level. This makes both passes have exactly the input height
many steps and preserves the exact negative direction chosen in KLAMirror.
-/

open Turing.MultiTapeTM
open CritFPTAS.KLA (LDLRes LDLInv ldlQ consL zeroWit ldlQM ldlQM_val)
open CriticalCounting.Walks.Solve (schur)

namespace FPTASBoth.LA.LDL

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev Out := Bool × Mat × Vec
abbrev Stack := List Mat
abbrev State := Mat × Stack × Out
abbrev encOut := encProd encBool (encProd encMat encVec)
abbrev encStack := encList encMat
abbrev encState := encProd encMat (encProd encStack encOut)

variable {n : ℕ}

def pack : LDLRes n → Out
  | .psd L D => (true,mat L,vec D)
  | .neg x => (false,[],vec x)

theorem pack_injective (n : ℕ) : Function.Injective (pack (n := n)) := by
  have vec_inj : Function.Injective (vec (n := n)) := by
    intro x y h
    funext i
    rw [← readV_eq x i,h,readV_eq]
  have mat_inj : Function.Injective (mat (m := n) (n := n)) := by
    intro A B h
    funext i j
    rw [← readM_eq A i j,h,readM_eq]
  intro o p h
  cases o with
  | psd L D =>
    cases p with
    | neg x => simp [pack] at h
    | psd R E =>
      have hL : L = R := mat_inj (congrArg (fun u : Out => u.2.1) h)
      have hD : D = E := vec_inj (congrArg (fun u : Out => u.2.2) h)
      rw [hL,hD]
  | neg x =>
    cases p with
    | psd R E => simp [pack] at h
    | neg y =>
      have hx : x = y := vec_inj (congrArg (fun u : Out => u.2.2) h)
      rw [hx]

def encLDL (n : ℕ) : LDLRes n ↪ List Bool :=
  ⟨fun o => encOut (pack o),encOut.injective.comp (pack_injective n)⟩

def seed : Out := (true,[],[])

def depth (A : Mat) := A.length - 1
def pivot (A : Mat) := readM A 0 0

def multipliers (A : Mat) : Vec :=
  tab (depth A) fun i => readM A (i+1) 0 / pivot A

def reduce (A : Mat) : Mat :=
  tabMat (depth A) (depth A) fun i j =>
    readM A (i+1) (j+1) - readM A (i+1) 0 / pivot A * readM A 0 (j+1)

def lower (A : Mat) : Mat := if decide (pivot A < 0) then [] else reduce A

def border (v : Vec) (L : Mat) : Mat :=
  (1 :: zeroVec v.length) :: ((List.range v.length).map fun i => readV v i :: row L i)

def offDiag (A : Mat) : Option ℕ :=
  (List.range (depth A)).find? (fun j => !decide (readM A 0 (j+1) = 0))

def witness (A : Mat) (j : ℕ) : Vec :=
  ((0 - readM A (j+1) (j+1) / (readM A 0 (j+1) + readM A 0 (j+1))) - readM A 0 (j+1)) ::
    unitVec (depth A) j

def extend (A : Mat) (o : Out) : Out :=
  if o.1 then (true,border (multipliers A) o.2.1,pivot A :: o.2.2)
  else (false,[],((0 - pivotDot A o.2.2) / pivot A) :: o.2.2)

def restore (A : Mat) (o : Out) : Out :=
  if decide (A.length = 0) then seed
  else if decide (pivot A < 0) then (false,[],1 :: zeroVec (depth A))
  else if decide (pivot A = 0) then
    if (offDiag A).isSome then (false,[],witness A ((offDiag A).getD 0))
    else extend A o
  else extend A o

def start (A : Mat) (t : Stack) : State := (A,t,seed)
def down (s : State) : State := start (lower s.1) (s.1 :: s.2.1)
def up (s : State) : State := ([],s.2.1.tail,restore (s.2.1.getD 0 []) s.2.2)

def descend (k : ℕ) (A : Mat) (t : Stack) : State := down^[k] (start A t)
def sweep (k : ℕ) (A : Mat) (t : Stack) : State := up^[k] (descend k A t)

/-- Interpret a raw list as a square matrix by padding or ignoring cells. -/
def square (A : Mat) : Mat := tabMat A.length A.length (readM A)
def solve (A : Mat) : Out := (sweep A.length (square A) []).2.2

theorem square_eq (S : Square n) : square (mat S) = mat S := by
  simp only [square,length_mat,tabMat_eq,readM_eq] <;> rfl

theorem depth_eq (S : Square (n+1)) : depth (mat S) = n := by
  rw [depth,length_mat,Nat.add_sub_cancel]

theorem pivot_eq (S : Square (n+1)) : pivot (mat S) = S 0 0 := readM_zero S

theorem multipliers_eq (S : Square (n+1)) :
    multipliers (mat S) = vec (fun i : Fin n => S i.succ 0 / S 0 0) := by
  simp only [multipliers,depth_eq,tab_eq,readM_succ_zero,pivot_eq]

theorem reduce_eq (S : Square (n+1)) : reduce (mat S) = mat (schur S) := by
  simp only [reduce,depth_eq,tabMat_eq,readM_succ,readM_succ_zero,pivot_eq,
    readM_zero_succ]
  rfl

theorem lower_zero (S : Square (n+1)) (h : S 0 0 = 0) :
    lower (mat S) = mat (S.submatrix Fin.succ Fin.succ) := by
  have he : schur S = S.submatrix Fin.succ Fin.succ := by
    funext i j
    simp [schur,h]
  simp [lower,pivot_eq,h,reduce_eq,he]

theorem border_eq (v : Fin n → ℚ) (L : Square n) :
    border (vec v) (mat L) = mat (consL v L) := by
  rw [border,length_vec,range_eq,zeroVec_eq]
  simp only [readV_eq,row_eq,vec_cons]
  unfold mat
  rw [List.ofFn_succ]
  simp only [consL,Fin.tail,Fin.cons_zero,Fin.cons_succ] <;> rfl

theorem offDiag_eq (S : Square (n+1)) :
    offDiag (mat S) =
      ((List.finRange n).find? (fun j => !decide (S 0 j.succ = 0))).map Fin.val := by
  have he : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intros
      simp
  rw [offDiag,depth_eq,← he,List.find?_map]
  simp only [Function.comp_def,readM_zero_succ]

theorem witness_eq (S : Square (n+1)) (j : Fin n) :
    witness (mat S) j.val = vec (zeroWit S j) := by
  rw [witness,depth_eq,readM_succ,readM_zero_succ,unitVec_eq,vec_cons] <;> rfl

theorem extend_psd (S : Square (n+1)) (L : Square n) (D : Fin n → ℚ) :
    extend (mat S) (pack (.psd L D)) =
      pack (n := n+1) (.psd (consL (fun i => S i.succ 0 / S 0 0) L) (Fin.cons (S 0 0) D)) := by
  change (true,border (multipliers (mat S)) (mat L),pivot (mat S) :: vec D) = _
  rw [multipliers_eq,border_eq,pivot_eq,vec_cons] <;> rfl

theorem extend_neg (S : Square (n+1)) (x : Fin n → ℚ) :
    extend (mat S) (pack (.neg x)) =
      pack (n := n+1) (.neg (Fin.cons ((0 - ∑ i, S 0 i.succ * x i) / S 0 0) x)) := by
  change (false,([] : Mat),((0 - pivotDot (mat S) (vec x)) / pivot (mat S)) :: vec x) = _
  rw [pivotDot_eq,pivot_eq,vec_cons] <;> rfl

theorem restore_negative (S : Square (n+1)) (h : S 0 0 < 0) (o : Out) :
    restore (mat S) o = pack (ldlQ (n+1) S) := by
  simp only [restore,length_mat,decide_eq_true_eq,if_neg (show n+1 ≠ 0 by omega),pivot_eq,
    if_pos h,depth_eq,zeroVec_eq,vec_cons,ldlQ,pack] <;> rfl

theorem restore_zero (S : Square (n+1)) (h : S 0 0 = 0) :
    restore (mat S) (pack (ldlQ n (S.submatrix Fin.succ Fin.succ))) =
      pack (ldlQ (n+1) S) := by
  have hn : ¬ S 0 0 < 0 := by simp [h]
  simp only [restore,length_mat,decide_eq_true_eq,if_neg (show n+1 ≠ 0 by omega),pivot_eq,
    if_neg hn,if_pos h,ldlQ,offDiag_eq]
  cases hf : (List.finRange n).find? (fun j => !decide (S 0 j.succ = 0)) with
  | some j => simp [witness_eq,pack]
  | none =>
    cases hr : ldlQ n (S.submatrix Fin.succ Fin.succ) with
    | psd L D => simp [extend_psd,h]
    | neg x => simp [extend_neg,h]

theorem restore_positive (S : Square (n+1)) (h : 0 < S 0 0) :
    restore (mat S) (pack (ldlQ n (schur S))) = pack (ldlQ (n+1) S) := by
  simp only [restore,length_mat,decide_eq_true_eq,if_neg (show n+1 ≠ 0 by omega),pivot_eq,
    if_neg (not_lt.mpr h.le),if_neg (ne_of_gt h),ldlQ]
  cases hr : ldlQ n (schur S) with
  | psd L D => exact extend_psd S L D
  | neg x => exact extend_neg S x

theorem empty_mat (S : Square 0) : mat S = [] := by simp [mat]
theorem empty_pack (S : Square 0) : pack (ldlQ 0 S) = seed := by
  simp [ldlQ,pack,mat,vec,seed]

/-- A lower level is strictly smaller unless it is empty. The relation preserves
the same size bound, including when the deeper answer will be discarded. -/
theorem level (S : Square n) :
    ∃ m, m ≤ n - 1 ∧ ∃ B : Square m,
      lower (mat S) = mat B ∧
      restore (mat S) (pack (ldlQ m B)) = pack (ldlQ n S) ∧
      ∀ σ, LDLInv σ n S → LDLInv σ m B := by
  cases n with
  | zero =>
    refine ⟨0,le_rfl,S,?_,?_,fun _ h => h⟩
    · rw [empty_mat] <;> rfl
    · rw [empty_mat,empty_pack] <;> rfl
  | succ n =>
    rcases lt_trichotomy (S 0 0) 0 with h|h|h
    · refine ⟨0,Nat.zero_le _,0,?_,restore_negative S h _,fun _ _ => trivial⟩
      simp [lower,pivot_eq,h,empty_mat]
    · exact ⟨n,le_rfl,_,lower_zero S h,restore_zero S h,fun _ hi => hi.2.2.1 h⟩
    · refine ⟨n,le_rfl,schur S,?_,restore_positive S h,fun _ hi => (hi.2.2.2 h).1⟩
      simp [lower,pivot_eq,not_lt.mpr h.le,reduce_eq]

theorem descend_succ (k : ℕ) (M : Mat) (t : Stack) :
    descend (k+1) M t = descend k (lower M) (M :: t) := by
  rw [descend,Function.iterate_succ_apply] <;> rfl

theorem pop (M : Mat) (t : Stack) (o : Out) :
    up ([],M::t,o) = ([],t,restore M o) := rfl

/-- The two iterations restore the original stack and exactly the result of
the fixed LDL implementation. Extra steps are paired empty frames. -/
theorem sweep_eq (k : ℕ) (S : Square n) (t : Stack) (h : n ≤ k) :
    sweep k (mat S) t = ([],t,pack (ldlQ n S)) := by
  induction k generalizing n t with
  | zero =>
    obtain rfl : n = 0 := by omega
    rw [empty_mat,empty_pack] <;> rfl
  | succ k ih =>
    obtain ⟨m,hm,B,hb,hr,_⟩ := level S
    have hs : sweep k (mat B) (mat S :: t) = ([],mat S :: t,pack (ldlQ m B)) :=
      ih (n := m) B _ (by omega)
    rw [sweep,descend_succ,hb,Function.iterate_succ_apply']
    unfold sweep at hs
    rw [hs,pop,hr]

theorem solve_eq (S : Square n) : solve (mat S) = pack (ldlQ n S) := by
  rw [solve,square_eq,length_mat,sweep_eq n S [] le_rfl]

theorem solve_val (S : Square n) : solve (mat S) = pack (ldlQM n S).val := by
  rw [ldlQM_val,solve_eq]

#print axioms level
#print axioms sweep_eq
#print axioms solve_val

end FPTASBoth.LA.LDL

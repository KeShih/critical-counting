import FPTASBoth.LA.Poly
import CritFPTAS.KLAMirror

/-! Rational operations used directly in KLA. The correctness statements refer
to both the pure definitions and the outputs of the original costed programs.
The rounding grid N is a binary natural, even if its value is exponential. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace FPTASBoth.LA

variable {m n : ℕ}

/-- The dot product in the LDL witness lift only uses columns after the pivot. -/
def pivotDot (A : Mat) (x : Vec) : ℚ := dot (row A 0).tail x

theorem pivotDot_eq (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (x : Fin n → ℚ) :
    pivotDot (mat A) (vec x) = ∑ i, A 0 i.succ * x i := by
  rw [pivotDot,row_zero,vec_tail,dot_eq]

theorem dotM_eq (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (x : Fin n → ℚ) :
    pivotDot (mat A) (vec x) = (CriticalCounting.Walks.Solve.dotM A x).val := by
  rw [CriticalCounting.Walks.Solve.dotM_val,pivotDot_eq]

def projRankOne (Q : Mat) (b : Vec) : Mat :=
  tabLike Q fun i j => readM Q i j - readV b i * readV b j / dot b b

def gramDefect (A : Mat) : Mat :=
  sub (ident A.length) (mul A.length (transpose A.length A) A)

def shrinkRound (γ : ℚ) (N : ℕ) (A : Mat) : Mat :=
  tabLike A fun i j => ((⌊(1 - γ) * readM A i j * N⌋ : ℤ) : ℚ) / (N : ℚ)

theorem projRankOne_eq (Q : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) :
    projRankOne (mat Q) (vec b) = mat (CritFPTAS.KLA.projRankOne Q b) := by
  simp only [projRankOne,tabLike_eq,readM_eq,readV_eq,dot_eq]
  rfl

theorem gramDefect_eq (A : Matrix (Fin n) (Fin n) ℚ) :
    gramDefect (mat A) = mat (CritFPTAS.KLA.gramDefect A) := by
  rw [gramDefect,length_mat,ident_eq,transpose_eq,mul_eq,sub_eq]
  apply congrArg (mat (m := n) (n := n))
  funext i j
  by_cases h : i.val = j.val <;>
    simp [CritFPTAS.KLA.gramDefect,Matrix.one_apply,Matrix.mul_apply,Fin.ext_iff,h]

theorem shrinkRound_eq (γ : ℚ) (N : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) :
    shrinkRound γ N (mat A) = mat (CritFPTAS.KLA.shrinkRound γ N A) := by
  simp only [shrinkRound,tabLike_eq,readM_eq]
  rfl

theorem readV_val (x : Fin n → ℚ) (i : Fin n) :
    readV (vec x) i.val = (CriticalCounting.Walks.Solve.readV x i).val :=
  readV_eq x i

theorem readM_val (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    readM (mat A) i.val j.val = (CriticalCounting.Walks.Solve.readM A i j).val :=
  readM_eq A i j

theorem zeroVecM_eq (n : ℕ) : zeroVec n = vec (CritFPTAS.KLA.zeroVecM n).val := by
  rw [CritFPTAS.KLA.zeroVecM_val,zeroVec_eq] <;> rfl

theorem zeroMatM_eq (n : ℕ) : zeroMat n n = mat (CritFPTAS.KLA.zeroMatM n).val := by
  rw [CritFPTAS.KLA.zeroMatM_val,zeroMat_eq]

theorem unitQM_eq (j : Fin n) : unitVec n j.val = vec (CritFPTAS.KLA.unitQM n j).val := by
  rw [CritFPTAS.KLA.unitQM_val,unitVec_eq] <;> rfl

theorem transposeM_eq (A : Matrix (Fin n) (Fin n) ℚ) :
    transpose n (mat A) = mat (CritFPTAS.KLA.transposeM A).val := by
  rw [CritFPTAS.KLA.transposeM_val,transpose_eq]

theorem mulVecM_eq (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) :
    mulVec (mat A) (vec x) = vec (CritFPTAS.KLA.mulVecM A x).val := by
  rw [CritFPTAS.KLA.mulVecM_val,mulVec_eq]

theorem projRankOneM_eq (Q : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) :
    projRankOne (mat Q) (vec b) = mat (CritFPTAS.KLA.projRankOneM Q b).val := by
  rw [CritFPTAS.KLA.projRankOneM_val,projRankOne_eq]

theorem gramDefectM_eq (A : Matrix (Fin n) (Fin n) ℚ) :
    gramDefect (mat A) = mat (CritFPTAS.KLA.gramDefectM A).val := by
  rw [CritFPTAS.KLA.gramDefectM_val,gramDefect_eq]

theorem shrinkRoundM_eq (γ : ℚ) (N : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) :
    shrinkRound γ N (mat A) = mat (CritFPTAS.KLA.shrinkRoundM γ N A).val := by
  rw [CritFPTAS.KLA.shrinkRoundM_val,shrinkRound_eq]

variable {X : Type} {e : X ↪ List Bool}
  {A : X → Mat} {b : X → Vec} {γ : X → ℚ} {N : X → ℕ}

theorem pivotDot_poly (hA : ComputableInPolyTime A e encMat)
    (hb : ComputableInPolyTime b e encVec) :
    ComputableInPolyTime (fun z => pivotDot (A z) (b z)) e encRat :=
  dot_poly ((listTail encRat).comp (row_poly hA (const 0))) hb

theorem projRankOne_poly (hA : ComputableInPolyTime A e encMat)
    (hb : ComputableInPolyTime b e encVec) :
    ComputableInPolyTime (fun z => projRankOne (A z) (b z)) e encMat := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hv := hb.comp hz.fst'
  exact tabLike_poly (f := fun z i j =>
    readM (A z) i j - readV (b z) i * readV (b z) j / dot (b z) (b z)) hA
    (rat_sub' (readM_poly (hA.comp hz.fst') hz.snd' hj)
      (rat_div' (rat_mul' (readV_poly hv hz.snd') (readV_poly hv hj)) (dot_poly hv hv)))

theorem gramDefect_poly (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => gramDefect (A z)) e encMat := by
  have hn := length_list' hA
  exact sub_poly (ident_poly hn) (mul_poly hn (transpose_poly hn hA) hA)

theorem shrinkRound_poly (hg : ComputableInPolyTime γ e encRat)
    (hN : ComputableInPolyTime N e encNat) (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => shrinkRound (γ z) (N z) (A z)) e encMat := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hq := rat_natCast.comp (hN.comp hz.fst')
  have ht := rat_mul' (rat_sub' (const 1) (hg.comp hz.fst'))
    (readM_poly (hA.comp hz.fst') hz.snd' hj)
  exact tabLike_poly (f := fun z i j =>
    ((⌊(1 - γ z) * readM (A z) i j * N z⌋ : ℤ) : ℚ) / (N z : ℚ)) hA
    (rat_div' (rat_intCast.comp (rat_floor' (rat_mul' ht hq))) hq)

#print axioms dotM_eq
#print axioms pivotDot_poly
#print axioms mulVecM_eq
#print axioms projRankOneM_eq
#print axioms gramDefectM_eq
#print axioms shrinkRoundM_eq
#print axioms projRankOne_poly
#print axioms gramDefect_poly
#print axioms shrinkRound_poly

end FPTASBoth.LA

import FPTASBoth.LA.LDLCert
import FPTASBoth.LA.LDLRows
import CritFPTAS.LOPercLemmas

/-! LO-PERC uses LDL three ways. The separator consumes the exact negative
vector. Extraction rescales the transposed factor. The output entry keeps
the original key in both branches, defaulting to a certified zero matrix. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS.KLA (LDLRes ldlQ)
open CritFPTAS.LOPerc (symQ symQM symQM_val negVec negVecM negVecM_val negInd negIndM
  negIndM_val facQ facQM facQM_val certEnt certEntM certEntM_val)

namespace FPTASBoth.LA.LDL

variable {n : ℕ}

def sym (A : Mat) : Mat := tabLike A fun i j => (readM A i j + readM A j i) / 2
def inspect (A : Mat) : Out := solve (sym A)
def negVector (o : Out) : Vec := if o.1 then zeroVec o.2.2.length else o.2.2
def violation (o : Out) : ℚ := if o.1 then 0 else 1

def factor (τ : ℚ) (A : Mat) : Mat :=
  let o := inspect A
  if o.1 then scaleRows (roots τ o.2.2) (transpose A.length o.2.1)
  else zeroMat A.length A.length

abbrev Fields := Mat × Mat × Vec
abbrev encFields := encProd encMat (encProd encMat encVec)

def fields (A : Mat) : Fields :=
  let o := solve (gramDefect A)
  if o.1 then (A,transpose A.length o.2.1,o.2.2)
  else (zeroMat A.length A.length,ident A.length,tab A.length fun _ => 1)

theorem sym_eq (A : Square n) : sym (mat A) = mat (symQ A) := by
  simp only [sym,tabLike_eq,readM_eq]
  rfl

theorem sym_val (A : Square n) : sym (mat A) = mat (symQM A).val := by
  rw [symQM_val,sym_eq]

theorem inspect_eq (A : Square n) : inspect (mat A) = pack (ldlQ n (symQ A)) := by
  rw [inspect,sym_eq,solve_eq]

theorem negVector_eq (o : LDLRes n) : negVector (pack o) = vec (negVec o) := by
  cases o with
  | psd L D => simp only [negVector,pack,if_true,length_vec,zeroVec_eq,negVec] <;> rfl
  | neg x => rfl

theorem violation_eq (o : LDLRes n) : violation (pack o) = negInd o := by
  cases o <;> rfl

theorem negVector_val (o : LDLRes n) : negVector (pack o) = vec (negVecM o).val := by
  rw [negVecM_val,negVector_eq]

theorem violation_val (o : LDLRes n) : violation (pack o) = (negIndM o).val := by
  rw [negIndM_val,violation_eq]

theorem factor_eq (τ : ℚ) (A : Square n) : factor τ (mat A) = mat (facQ τ A) := by
  simp only [factor,inspect_eq,length_mat,facQ]
  cases ldlQ n (symQ A) with
  | psd L D =>
    simp only [pack,if_true,roots_eq,transpose_eq,scaleRows_eq] <;> rfl
  | neg x => exact zeroMat_eq n n

theorem factor_val (τ : ℚ) (A : Square n) :
    factor τ (mat A) = mat (facQM τ A).val := by
  rw [facQM_val,factor_eq]

def packFields {V : Type} {d : ℕ} (c : CritFPTAS.CEntry V d n) : Fields :=
  (mat c.A,mat c.L,vec c.D)

theorem fields_eq {V : Type} [DecidableEq V] {d : ℕ} (k : CritFPTAS.TKey V d)
    (A : Square n) : fields (mat A) = packFields (certEnt k A) := by
  simp only [fields,gramDefect_eq,solve_eq,length_mat,certEnt,CritFPTAS.KLA.contrCertOfLDL]
  cases ldlQ n (CritFPTAS.KLA.gramDefect A) with
  | psd L D => simp only [pack,if_true,transpose_eq,packFields]
  | neg x =>
    simp only [pack,Bool.false_eq_true,if_false,zeroMat_eq,ident_eq,tab_eq,packFields]

theorem fields_val {V : Type} [DecidableEq V] {d : ℕ} (k : CritFPTAS.TKey V d)
    (A : Square n) : fields (mat A) = packFields (certEntM k A).val := by
  rw [certEntM_val,fields_eq k]

variable {X : Type} {e : X ↪ List Bool} {A : X → Mat} {τ : X → ℚ}

theorem sym_poly (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => sym (A z)) e encMat := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have h := hA.comp hz.fst'
  exact tabLike_poly (f := fun z i j => (readM (A z) i j + readM (A z) j i) / 2) hA
    (rat_div' (rat_add' (readM_poly h hz.snd' hj) (readM_poly h hj hz.snd')) (const 2))

theorem inspect_poly (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => inspect (A z)) e encOut :=
  solve_poly.comp (sym_poly hA)

theorem negVector_poly : ComputableInPolyTime negVector encOut encVec := by
  have h : ComputableInPolyTime (fun o : Out => o) encOut encOut := ComputableInPolyTime.id'
  have hv := h.snd'.snd'
  exact ComputableInPolyTime.ite h.fst' (zeroVec_poly (length_list' hv)) hv

theorem violation_poly : ComputableInPolyTime violation encOut encRat :=
  ComputableInPolyTime.ite (ComputableInPolyTime.fst encBool (encProd encMat encVec))
    (const 0) (const 1)

theorem factor_poly (ht : ComputableInPolyTime τ e encRat)
    (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => factor (τ z) (A z)) e encMat := by
  have ho := inspect_poly hA
  have hn := length_list' hA
  exact ComputableInPolyTime.ite ho.fst'
    (scaleRows_poly (roots_poly ht ho.snd'.snd') (transpose_poly hn ho.snd'.fst'))
    (zeroMat_poly hn hn)

theorem fields_poly (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => fields (A z)) e encFields := by
  have ho := solve_poly.comp (gramDefect_poly hA)
  have hn := length_list' hA
  have hv := tab_poly (f := fun _ _ => 1) hn (const 1)
  exact ComputableInPolyTime.ite ho.fst'
    (hA.prod ((transpose_poly hn ho.snd'.fst').prod ho.snd'.snd'))
    ((zeroMat_poly hn hn).prod ((ident_poly hn).prod hv))

theorem run_factor {E : Type} (d : E → ℕ) (S : ∀ x, Square (d x)) (t : E → ℚ) :
    Run (α := fun x => Square (d x)) (encProd encRat encMat) (fun x => (t x,mat (S x)))
      encMat (fun _ => mat) (fun x => facQM (t x) (S x)) :=
  Run.of_value ⟨_,factor_poly (ComputableInPolyTime.fst encRat encMat)
    (ComputableInPolyTime.snd encRat encMat),fun x => factor_val (t x) (S x)⟩

#print axioms inspect_eq
#print axioms negVector_val
#print axioms violation_val
#print axioms factor_val
#print axioms fields_val
#print axioms factor_poly
#print axioms fields_poly
#print axioms run_factor

end FPTASBoth.LA.LDL

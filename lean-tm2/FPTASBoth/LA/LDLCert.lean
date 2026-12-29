import FPTASBoth.LA.LDLPoly

/-! The optional contraction certificate is a separate projection. The LDL
machine itself retains the negative witness for use in a separating cut. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS.KLA (ldlQ contrCertOfLDL contrCertOfLDLM contrCertOfLDLM_val)

namespace FPTASBoth.LA.LDL

abbrev Cert (n : ℕ) := Option (Square n × (Fin n → ℚ))
abbrev encCert := encSilentOption (encProd encMat encVec)

def packCert {n : ℕ} (c : Cert n) : Option (Mat × Vec) :=
  c.map fun p => (mat p.1,vec p.2)

def certificate (A : Mat) : Option (Mat × Vec) :=
  let o := solve (gramDefect A)
  if o.1 then some (transpose A.length o.2.1,o.2.2) else none

theorem certificate_eq {n : ℕ} (A : Square n) :
    certificate (mat A) = packCert (contrCertOfLDL A) := by
  simp only [certificate,gramDefect_eq,solve_eq,length_mat,contrCertOfLDL]
  cases ldlQ n (CritFPTAS.KLA.gramDefect A) with
  | neg _ => rfl
  | psd L D => simp [pack,packCert,transpose_eq]

theorem certificate_val {n : ℕ} (A : Square n) :
    certificate (mat A) = packCert (contrCertOfLDLM A).val := by
  rw [contrCertOfLDLM_val,certificate_eq]

theorem certificate_poly : ComputableInPolyTime certificate encMat encCert := by
  have h : ComputableInPolyTime (fun A : Mat => A) encMat encMat := ComputableInPolyTime.id'
  have ho := solve_poly.comp (gramDefect_poly h)
  have ht := transpose_poly (length_list encVec) ho.snd'.fst'
  exact ComputableInPolyTime.ite ho.fst'
    ((optionSome (encProd encMat encVec)).comp (ht.prod ho.snd'.snd')) (const none)

theorem run_certificate {E : Type} (n : E → ℕ) (S : ∀ x, Square (n x)) :
    Run (α := fun x => Cert (n x)) encMat (fun x => mat (S x))
      encCert (fun _ => packCert) (fun x => contrCertOfLDLM (S x)) :=
  Run.of_value ⟨certificate,certificate_poly,fun x => certificate_val (S x)⟩

#print axioms certificate_val
#print axioms certificate_poly
#print axioms run_certificate

end FPTASBoth.LA.LDL

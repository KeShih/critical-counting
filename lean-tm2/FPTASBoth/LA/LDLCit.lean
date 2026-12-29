import FPTASBoth.LA.LDLRows
import CritFPTAS.CITNMN_val

/-! CIT whitening from a budgeted inverse. The caller's budget covers
inversion on the factor branch. The other branch returns a square zero
matrix and uses no inverse correctness assumption. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS.KLA (ldlQ ldlQM ldlQM_val invQM invQM_val)
open CritFPTAS.CITN (arrMat whitenArr)
open CritFPTAS.CITNM (whitenM)
open CriticalCounting.Ising.Cost.TimeM (time_bind)

namespace FPTASBoth.LA.LDL

def whitenWith (p : Mat × ℕ → Mat) (A : Mat) (ρ : ℚ) (t : ℕ) : Mat :=
  let o := solve A
  if o.1 then scaleRows (inverseRoots ρ o.2.2) (p (o.2.1,t))
  else zeroMat A.length A.length

theorem whitenWith_val {p : Mat × ℕ → Mat}
    (hp : ∀ n (L : Square n) t, (invQM n L).time ≤ t →
      p (mat L,t) = mat (invQM n L).val)
    {n : ℕ} (A : Square n) (ρ : ℚ) (t : ℕ) (ht : (whitenM n A ρ).time ≤ t) :
    whitenWith p (mat A) ρ t = mat (m := n) (n := n) (whitenM n A ρ).val := by
  rw [CritFPTAS.CITNM.NV.whitenM_val]
  change _ = mat (arrMat n (whitenArr n A ρ))
  simp only [whitenWith,solve_eq,length_mat,whitenArr]
  cases h : ldlQ n A with
  | psd L D =>
    have hv : (ldlQM n A).val = .psd L D := (ldlQM_val n A).trans h
    have hi : (invQM n L).time ≤ t := by
      simp only [whitenM,time_bind,hv] at ht
      omega
    simp only [pack,if_true,inverseRoots_eq,hp n L t hi,invQM_val,scaleRows_eq,
      CritFPTAS.CITN.N.cuts_sub_arrMat_mkArr] <;> rfl
  | neg x =>
    simp only [pack,Bool.false_eq_true,if_false,zeroMat_eq,
      CritFPTAS.CITN.N.cuts_sub_arrMat_mkArr] <;> rfl

theorem whitenWith_poly {p : Mat × ℕ → Mat}
    (hp : ComputableInPolyTime p (encProd encMat encUnary) encMat) :
    ComputableInPolyTime (fun z : (Mat × ℚ) × ℕ => whitenWith p z.1.1 z.1.2 z.2)
      (encProd (encProd encMat encRat) encUnary) encMat := by
  have hz := ComputableInPolyTime.fst (encProd encMat encRat) encUnary
  have ht := ComputableInPolyTime.snd (encProd encMat encRat) encUnary
  have ho := solve_poly.comp hz.fst'
  have hn := length_list' hz.fst'
  exact ComputableInPolyTime.ite ho.fst'
    (scaleRows_poly (inverseRoots_poly hz.snd' ho.snd'.snd')
      (hp.comp (ho.snd'.fst'.prod ht)))
    (zeroMat_poly hn hn)

/-- Instantiate the premise with the inverse machine on the family of
all rational square matrices paired with their dimensions. -/
theorem run_whiten {E : Type} (n : E → ℕ) (A : ∀ x, Square (n x)) (ρ : E → ℚ)
    (hi : Run (α := fun u : Σ m : ℕ, Square m => Square u.1)
      encMat (fun u => mat u.2) encMat (fun _ => mat) (fun u => invQM u.1 u.2)) :
    Run (α := fun x => Fin (n x) → Fin (n x) → ℚ)
      (encProd encMat encRat) (fun x => (mat (A x),ρ x))
      encMat (fun x => mat (m := n x) (n := n x))
      (fun x => whitenM (n x) (A x) (ρ x)) := by
  obtain ⟨p,hp,he⟩ := hi
  refine ⟨_,whitenWith_poly hp,?_⟩
  intro x t ht
  exact whitenWith_val (p := p) (fun m L => he ⟨m,L⟩) (A x) (ρ x) t ht

#print axioms whitenWith_val
#print axioms whitenWith_poly
#print axioms run_whiten

end FPTASBoth.LA.LDL

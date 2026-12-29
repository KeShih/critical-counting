import FPTASBoth.LA.Inverse
import FPTASBoth.LA.LDLCit

/-! CIT whitening with the actual Gaussian inverse. The machine can also
run directly on the raw pair without a budget. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS.CITNM (whitenM)

namespace FPTASBoth.LA

theorem runWhitenM {E : Type} (n : E → ℕ) (A : ∀ x, LDL.Square (n x)) (ρ : E → ℚ) :
    Run (α := fun x => Fin (n x) → Fin (n x) → ℚ)
      (encProd encMat encRat) (fun x => (mat (A x),ρ x))
      encMat (fun x => mat (m := n x) (n := n x))
      (fun x => whitenM (n x) (A x) (ρ x)) :=
  LDL.run_whiten n A ρ
    (runInvQM (fun u : Σ m : ℕ, LDL.Square m => u.1) (fun u => u.2))

def whiten (A : Mat) (ρ : ℚ) : Mat :=
  let o := LDL.solve A
  if o.1 then LDL.scaleRows (LDL.inverseRoots ρ o.2.2) (inverse o.2.1)
  else zeroMat A.length A.length

theorem whiten_val {n : ℕ} (A : LDL.Square n) (ρ : ℚ) :
    whiten (mat A) ρ = mat (m := n) (n := n) (whitenM n A ρ).val :=
  LDL.whitenWith_val (p := fun z => inverse z.1)
    (fun _ L _ _ => inverse_val L) A ρ (whitenM n A ρ).time le_rfl

theorem whiten_eq {n : ℕ} (A : LDL.Square n) (ρ : ℚ) :
    whiten (mat A) ρ =
      mat (CritFPTAS.CITN.arrMat n (CritFPTAS.CITN.whitenArr n A ρ)) := by
  rw [whiten_val,CritFPTAS.CITNM.NV.whitenM_val] <;> rfl

theorem whiten_poly {X : Type} {e : X ↪ List Bool} {A : X → Mat} {ρ : X → ℚ}
    (hA : ComputableInPolyTime A e encMat) (hρ : ComputableInPolyTime ρ e encRat) :
    ComputableInPolyTime (fun z => whiten (A z) (ρ z)) e encMat := by
  have ho := LDL.solve_poly.comp hA
  have hn := length_list' hA
  exact ComputableInPolyTime.ite ho.fst'
    (LDL.scaleRows_poly (LDL.inverseRoots_poly hρ ho.snd'.snd') (inverse_poly ho.snd'.fst'))
    (zeroMat_poly hn hn)

#print axioms runWhitenM
#print axioms whiten_val
#print axioms whiten_eq
#print axioms whiten_poly

end FPTASBoth.LA

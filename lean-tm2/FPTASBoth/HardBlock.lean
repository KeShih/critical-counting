import FPTASBoth.HardBlockFold
import CritFPTAS.MSARunN_mixUVM_val

/-! Total absolute scale, per-term tolerance and the complete list
assembly in compQ. The last machine takes the stored Kronecker terms,
with each term's two heights and coefficient. The correctness statement
uses the actual termsE list. Computing the term inputs is separate. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT Prec DirectedProblem LocalTable PublicTable LPair)
open CritFPTAS.ContactAsm (JTermE termsE sigTot compQ)
open CritFPTAS.KEnum (SuppEnum)
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (val_bind' addQ_v divQ_v)

namespace FPTASBoth.HardInput.Store.Block
variable {n d r : ℕ}

def mass (qs : List ℚ) := (qs.map fun q => |q|).sum
def tolerance (η : ℚ) (qs : List ℚ) := η / (mass qs + 1)

theorem mass_poly : ComputableInPolyTime mass (encList encRat) encRat := by
  have h : ComputableInPolyTime (fun q : ℚ => |q|) encRat encRat :=
    (rat_max.comp (ComputableInPolyTime.id'.prod rat_neg)).of_enc_eq
      fun q => congrArg encRat (abs_eq_max_neg (a := q))
  exact rat_sum.comp (ComputableInPolyTime.map h)

theorem tolerance_poly {X : Type} {e : X ↪ List Bool} {η : X → ℚ} {qs : X → List ℚ}
    (hη : ComputableInPolyTime η e encRat)
    (hq : ComputableInPolyTime qs e (encList encRat)) :
    ComputableInPolyTime (fun x => tolerance (η x) (qs x)) e encRat :=
  rat_div' hη (rat_add' (mass_poly.comp hq) (ComputableInPolyTime.const 1))

theorem tolerance_eq (η : ℚ) (ts : List (JTermE (Fin n) d)) :
    tolerance η (ts.map fun t => t.τ.σ) = η / (sigTot ts + 1) := by
  simp only [tolerance, mass, List.map_map, Function.comp_def, sigTot]

def toleranceM {V : Type} (η : ℚ) (ts : List (CritFPTAS.MSARun.TSpec V d)) : TimeM ℚ := do
  let st ← sumL (fun s => CritFPTAS.CITNM.absQM s.σ) ts
  let den ← addQ st 1
  divQ η den

theorem toleranceM_eq {V : Type} (η : ℚ) (ts : List (CritFPTAS.MSARun.TSpec V d)) :
    tolerance η (ts.map fun s => s.σ) = (toleranceM η ts).val := by
  simp only [tolerance, mass, List.map_map, Function.comp_def, toleranceM, val_bind',
    sumL_val, CritFPTAS.MSARun.absQM_val', addQ_v, divQ_v]

abbrev Term := Obj × ℕ × ℕ × ℚ
abbrev encTerm : Term ↪ List Bool :=
  encProd encObj (encProd encUnary (encProd encUnary encRat))

def finishAll (xs : List Term) : Obj :=
  sumObj (xs.map fun z => finishTerm z.1 z.2.1 z.2.2.1 z.2.2.2)

theorem finishAll_poly : ComputableInPolyTime finishAll (encList encTerm) encObj := by
  have hz : ComputableInPolyTime (fun z : Term => z) encTerm encTerm := ComputableInPolyTime.id'
  exact sumObj_poly (ComputableInPolyTime.map (finishTerm_poly hz.fst' hz.snd'.fst'
    hz.snd'.snd'.fst' hz.snd'.snd'.snd'))

/-- Semantic input to the list machine. -/
def termData (p : Prec) (P : DirectedProblem (Fin n) d) (δ : ℚ) (z : JTermE (Fin n) d) : Term :=
  (obj (CritFPTAS.I4.kronObj z.τ
    (CritFPTAS.CITN.citN p (Fin n) P z.τ.tab z.sE z.τ.h δ)), z.τ.hU, z.τ.h, z.τ.σ)

theorem finishAll_compQ {Lv : ℕ} (tab : LocalTable d r) (hd : 2 ≤ d) (p : Prec)
    (P : DirectedProblem (Fin n) d) (tabs : ℕ → PublicTable (Fin n) d)
    (sEs : (t : ℕ) → SuppEnum (tabs t)) (x : LPair (Fin n) d Lv)
    (t : ℕ) (η : ℚ) (cmp : Bool) :
    let ts := termsE tab hd P tabs sEs x t cmp
    let δ := tolerance η (ts.map fun z => z.τ.σ)
    finishAll (ts.map (termData p P δ)) = obj (compQ tab hd p P tabs sEs x t η cmp) := by
  dsimp only
  rw [tolerance_eq, compQ, ← sumObj_eq]
  simp only [finishAll, termData, List.map_map, Function.comp_def,
    finishTerm_eq, CritFPTAS.ContactAsm.jtermQ]

#print axioms toleranceM_eq
#print axioms tolerance_poly
#print axioms finishAll_poly
#print axioms finishAll_compQ
end FPTASBoth.HardInput.Store.Block

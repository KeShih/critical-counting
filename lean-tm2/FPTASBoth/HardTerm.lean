import FPTASBoth.HardTermRows
import CritFPTAS.MSARunN_compQM_val
import Batteries.Tactic.OpenPrivate

/-! Contact row reduction. We need only the CIT objective for each
actual joint table, with the row and one request as input. Both the
argument list and all postprocessing are computed here. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem LPair LocalTable ObjRepT Prec PublicTable epsN)
open CritFPTAS.MSA (MSAConsts)
open CritFPTAS.MSARun (TSpec termSpecsM locC tabsR sEsR)
open CritFPTAS.ContactAsm (compQ termsE)
open CritFPTAS.KEnum (SuppEnum)
namespace FPTASBoth.HardInput.Store.Terms
open private termSpecsM_val from CritFPTAS.MSARunN_compQM_val

variable {n d r : ℕ}

section Pure
variable (tab : LocalTable d r) (hd : 2 ≤ d) (p : Prec) (P : DirectedProblem (Fin n) d)
    (tabs : ℕ → PublicTable (Fin n) d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (x : LPair (Fin n) d n) (t : ℕ) (η : ℚ) (cmp : Bool)

theorem source_eq :
    (termSpecsM (locC tab) hd P.S.card x t cmp).val.map (Kron.source tab P tabs sEs t cmp) =
      termsE tab hd P tabs sEs x t cmp :=
  termSpecsM_val tab hd P tabs sEs x t cmp

theorem material_eq :
    let ts := (termSpecsM (locC tab) hd P.S.card x t cmp).val
    let δ := Block.tolerance η (ts.map fun s => s.σ)
    Block.finishAll (ts.map fun s => Kron.material tab (Kron.actual P tabs t cmp s)
      (obj (Kron.core tab P tabs sEs t cmp s p δ))) =
      obj (compQ tab hd p P tabs sEs x t η cmp) := by
  have he := Block.finishAll_compQ tab hd p P tabs sEs x t η cmp
  dsimp only at he ⊢
  rw [← source_eq tab hd P tabs sEs x t cmp] at he
  simp only [List.map_map,Function.comp_def] at he
  simp only [Kron.material_eq tab P tabs sEs t cmp]
  exact he

end Pure

variable (K : MSAConsts d) (b : Bool)

def core (z : Row K) (s : TSpec (Fin (visit K z).x.n) d) :
    ObjRepT (Fin (visit K z).x.n) d :=
  let a := visit K z
  Kron.core K.tab (problem a) (tabsR K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m))
    (sEsR K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m)) z.2.val b s K.p (precision K b z)

theorem contact_eq (z : Row K) :
    Block.finishAll ((specs K b z).map fun s =>
      Kron.material K.tab (arg K b z s).1 (obj (core K b z s))) =
      obj (contact K b z) := by
  let a := visit K z
  have he := material_eq K.tab K.hd K.p (problem a)
    (tabsR K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m))
    (sEsR K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m))
    (scaled K z) z.2.val (eta K z) b
  cases b <;> exact he

/-- Uniform reduction for the actual contact objective. Repeated terms
are visited with multiplicity. No injectivity of the term code is needed. -/
theorem contact_realize
    (hcit : Realize encMember (memberInput K b) encObj
      (fun w => obj (core K b w.1 w.2.val))) :
    Realize encRow (rowInput K) encObj (fun z => obj (contact K b z)) := by
  obtain ⟨u,hu,eu⟩ := arguments_realize K b
  obtain ⟨v,hv,ev⟩ := hcit
  have ha := (ComputableInPolyTime.snd encRow encArg).fst'
  have hm := mapWithInput (f := fun a p => Kron.material K.tab p.1 (v (a,p)))
    hu (Kron.material_poly K.tab ha hv)
  refine ⟨_,Block.finishAll_poly.comp hm,?_⟩
  intro z
  change Block.finishAll ((u (rowInput K z)).map fun p =>
    Kron.material K.tab p.1 (v (rowInput K z,p))) = obj (contact K b z)
  rw [eu z, List.map_map, ← contact_eq K b z]
  apply congrArg Block.finishAll
  refine List.map_congr_left fun s hs => ?_
  exact congrArg (Kron.material K.tab (arg K b z s).1) (ev ⟨z,⟨s,hs⟩⟩)

#print axioms source_eq
#print axioms material_eq
#print axioms contact_eq
#print axioms contact_realize
end FPTASBoth.HardInput.Store.Terms

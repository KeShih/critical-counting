import FPTASBoth.HardBlockPoly
import FPTASBoth.Run
import CritFPTAS.MSARunContactM

/-! Specialize the flat block construction to the charged contact
routines. All raw machines ignore the time argument. -/

open Turing.MultiTapeTM
open CritFPTAS (ObjRepT)
open CritFPTAS.MSARun
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL_val tabF_val val_bind' pure_v mulQ_v)
open CriticalCounting.Walks.Solve (tabM_val readM_val)

namespace FPTASBoth.HardInput.Store.Block
variable {n d : ℕ} {V : Type}

private theorem val_cases {m n : ℕ} (f : Fin m → TimeM ℚ) (g : Fin n → TimeM ℚ)
    (i : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => TimeM ℚ) f g i).val =
      Fin.addCases (motive := fun _ => ℚ) (fun j => (f j).val) (fun j => (g j).val) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem bsumM_val (a b : ObjRepT V d) : (bsumM a b).val = ObjRepT.bsum a b := by
  have hl (C : Matrix (Fin a.r) (Fin a.r) ℚ) :
      (blk₁M (rb := b.r) C).val = ObjRepT.blk₁ C := by
    funext i j
    simp only [blk₁M, tabM_val, val_cases, readM_val, pure_v, ObjRepT.blk₁]
  have hr (C : Matrix (Fin b.r) (Fin b.r) ℚ) :
      (blk₂M (ra := a.r) C).val = ObjRepT.blk₂ C := by
    funext i j
    simp only [blk₂M, tabM_val, val_cases, readM_val, pure_v, ObjRepT.blk₂]
  simp only [bsumM, val_bind', mapL_val, pure_v, hl, hr, catM, flatMapL_val, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, appendVM, tabF_val, val_cases, readF, val_charge,
    ObjRepT.bsum, Fin.append]

theorem sumM_val (os : List (ObjRepT V d)) :
    (objSumLM os).val = CritFPTAS.ContactAsm.objSumL os := by
  induction os with
  | nil => rfl
  | cons a os ih =>
    simp only [objSumLM, val_bind', ih, bsumM_val, CritFPTAS.ContactAsm.objSumL]

theorem scaleM_val (q : ℚ) (a : ObjRepT V d) :
    (smulQM q a).val = ObjRepT.smulQ q a := by
  simp only [smulQM, val_bind', tabF_val, pure_v, readF, mulQ_v, val_charge, ObjRepT.smulQ]

theorem bsumM_eq (a b : ObjRepT (Fin n) d) :
    bsum (obj a) (obj b) = obj (bsumM a b).val := by
  rw [bsumM_val, bsum_eq]

theorem sumM_eq (os : List (ObjRepT (Fin n) d)) :
    sumObj (os.map obj) = obj (objSumLM os).val := by
  rw [sumM_val, sumObj_eq]

theorem scaleM_eq (q : ℚ) (a : ObjRepT (Fin n) d) :
    scale q (obj a) = obj (smulQM q a).val := by
  rw [scaleM_val, scale_eq]

section Realizations
variable {E X : Type} {e : X ↪ List Bool} {ρ : E → X} {size : E → ℕ}
  {a b : (x : E) → ObjRepT (Fin (size x)) d}
  {os : (x : E) → List (ObjRepT (Fin (size x)) d)} {q : E → ℚ}

theorem bsumRun (ha : Realize e ρ encObj (fun x => obj (a x)))
    (hb : Realize e ρ encObj (fun x => obj (b x))) :
    Run (α := fun x => ObjRepT (Fin (size x)) d) e ρ encObj (fun _ => obj)
      (fun x => bsumM (a x) (b x)) := by
  apply Run.of_value
  obtain ⟨_,ha,ea⟩ := ha
  obtain ⟨_,hb,eb⟩ := hb
  refine ⟨_,bsum_poly ha hb,fun x => ?_⟩
  rw [ea x, eb x, bsumM_eq]

theorem sumRun (ho : Realize e ρ (encList encObj) (fun x => (os x).map obj)) :
    Run (α := fun x => ObjRepT (Fin (size x)) d) e ρ encObj (fun _ => obj)
      (fun x => objSumLM (os x)) := by
  apply Run.of_value
  obtain ⟨_,ho,eo⟩ := ho
  refine ⟨_,sumObj_poly ho,fun x => ?_⟩
  rw [eo x, sumM_eq]

theorem scaleRun (hq : Realize e ρ encRat q)
    (ha : Realize e ρ encObj (fun x => obj (a x))) :
    Run (α := fun x => ObjRepT (Fin (size x)) d) e ρ encObj (fun _ => obj)
      (fun x => smulQM (q x) (a x)) := by
  apply Run.of_value
  obtain ⟨_,hq,eq⟩ := hq
  obtain ⟨_,ha,ea⟩ := ha
  refine ⟨_,scale_poly hq ha,fun x => ?_⟩
  rw [eq x, ea x, scaleM_eq]

end Realizations

/-- A fused interface for a list of weighted terms. The coefficient of
each objective affects just its final vector. -/
def weighted (xs : List (ℚ × Obj)) : Obj :=
  sumObj (xs.map fun p => scale p.1 p.2)

theorem weighted_poly :
    ComputableInPolyTime weighted (encList (encProd encRat encObj)) encObj :=
  sumObj_poly (ComputableInPolyTime.map scale_machine)

theorem weighted_eq (xs : List (ℚ × ObjRepT (Fin n) d)) :
    weighted (xs.map fun p => (p.1, obj p.2)) =
      obj (CritFPTAS.ContactAsm.objSumL (xs.map fun p => ObjRepT.smulQ p.1 p.2)) := by
  rw [weighted, ← sumObj_eq]
  simp only [List.map_map, Function.comp_def, scale_eq]

#print axioms sumObj_eq
#print axioms sumObj_machine
#print axioms scale_machine
#print axioms bsumRun
#print axioms sumRun
#print axioms scaleRun
#print axioms weighted_poly
#print axioms weighted_eq
end FPTASBoth.HardInput.Store.Block

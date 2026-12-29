import FPTASBoth.LA.InverseSize
import FPTASBoth.LA.LDLPoly
import FPTASBoth.Run

/-! One polynomial-time solver on raw lists, then one polynomial-time
inverse routine on all input dimensions. The routines agree with KLA on
every square matrix, including inputs on which zero pivots are skipped.
This states the exact semantics of invQ even for singular matrices. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace FPTASBoth.LA

namespace Elim

open LDL (Stack encStack)

variable {X : Type} {e : X ↪ List Bool} {A : X → Mat}
    {v x : X → Vec} {s : X → Stack}

theorem rhs_poly (hA : ComputableInPolyTime A e encMat)
    (hv : ComputableInPolyTime v e encVec) :
    ComputableInPolyTime (fun z => rhs (A z) (v z)) e encVec := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hi := unary_add' (ComputableInPolyTime.snd e encUnary) (const 1)
  have ha := hA.comp hz
  have hy := hv.comp hz
  have hm := rat_div' (readM_poly ha hi (const 0)) (LDL.pivot_poly ha)
  exact tab_poly (f := fun z i =>
    readV (v z) (i+1) - readM (A z) (i+1) 0 / LDL.pivot (A z) * readV (v z) 0)
    (LDL.depth_poly hA)
    (rat_sub' (readV_poly hy hi) (rat_mul' hm (readV_poly hy (const 0))))

theorem back_poly (hA : ComputableInPolyTime A e encMat)
    (hv : ComputableInPolyTime v e encVec) (hx : ComputableInPolyTime x e encVec) :
    ComputableInPolyTime (fun z => back (A z) (v z) (x z)) e encRat :=
  rat_div' (rat_sub' (readV_poly hv (const 0)) (pivotDot_poly hA hx)) (LDL.pivot_poly hA)

theorem top_poly (hs : ComputableInPolyTime s e encStack) :
    ComputableInPolyTime (fun z => top (s z)) e encMat :=
  listGetDWithInput hs (const 0) []

theorem firstRow_poly (hs : ComputableInPolyTime s e encStack) :
    ComputableInPolyTime (fun z => firstRow (s z)) e encVec :=
  row_poly (top_poly hs) (const 0)

theorem down_poly : ComputableInPolyTime down encStack encStack := by
  have hs : ComputableInPolyTime (fun t : Stack => t) encStack encStack :=
    ComputableInPolyTime.id'
  have ha := (listTail encVec).comp (top_poly hs)
  have hframe := (cons encVec).comp
    ((rhs_poly ha (firstRow_poly hs)).prod (LDL.reduce_poly ha))
  exact (cons encMat).comp (hframe.prod hs)

theorem up_poly : ComputableInPolyTime up encStack encStack := by
  have hs : ComputableInPolyTime (fun t : Stack => t) encStack encStack :=
    ComputableInPolyTime.id'
  have ht := (listTail encMat).comp hs
  have ha := (listTail encVec).comp (top_poly ht)
  have hx := firstRow_poly hs
  have hv := (cons encRat).comp ((back_poly ha (firstRow_poly ht) hx).prod hx)
  have ho := (cons encVec).comp (hv.prod (const ([] : Mat)))
  exact (cons encMat).comp (ho.prod ((listTail encMat).comp ht))

theorem pad_poly (hA : ComputableInPolyTime A e encMat)
    (hv : ComputableInPolyTime v e encVec) :
    ComputableInPolyTime (fun z => pad (A z) (v z)) e encVec :=
  tab_poly (f := fun z i => readV (v z) i) (length_list' hA)
    (readV_poly (hv.comp (ComputableInPolyTime.fst e encUnary))
      (ComputableInPolyTime.snd e encUnary))

theorem sweep_poly :
    ComputableInPolyTime (fun z : Mat × Vec =>
      sweep z.1.length (LDL.square z.1) (pad z.1 z.2) []) encInput encStack := by
  have hA := ComputableInPolyTime.fst encMat encVec
  have hv := ComputableInPolyTime.snd encMat encVec
  have hn := length_list' hA
  have hp := pad_poly hA hv
  have hf := (cons encVec).comp (hp.prod (LDL.square_poly.comp hA))
  have hi := (cons encMat).comp (hf.prod (const ([] : Stack)))
  have hd : ComputableInPolyTime (fun z : Mat × Vec =>
      descend z.1.length (LDL.square z.1) (pad z.1 z.2) []) encInput encStack :=
    ComputableInPolyTime.iterate hn hi down_poly bound_poly (fun z => (uniform_bound z).1)
  exact ComputableInPolyTime.iterate hn hd up_poly bound_poly (fun z => (uniform_bound z).2)

end Elim

theorem solveLinear_raw :
    ComputableInPolyTime (fun z : Mat × Vec => solveLinear z.1 z.2)
      (encProd encMat encVec) encVec :=
  Elim.firstRow_poly Elim.sweep_poly

theorem solveLinear_poly {X : Type} {e : X ↪ List Bool} {A : X → Mat} {v : X → Vec}
    (hA : ComputableInPolyTime A e encMat) (hv : ComputableInPolyTime v e encVec) :
    ComputableInPolyTime (fun x => solveLinear (A x) (v x)) e encVec :=
  solveLinear_raw.comp (hA.prod hv)

theorem inverseColumns_poly {X : Type} {e : X ↪ List Bool} {A : X → Mat}
    (h : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun x => inverseColumns (A x)) e encMat := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hj := ComputableInPolyTime.snd e encUnary
  have hn := length_list' h
  exact listTabulate (g := fun x j => solveLinear (A x) (unitVec (A x).length j)) hn
    (solveLinear_poly (h.comp hz) (unitVec_poly (hn.comp hz) hj))

theorem inverse_poly {X : Type} {e : X ↪ List Bool} {A : X → Mat}
    (h : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun x => inverse (A x)) e encMat :=
  transpose_poly (length_list' h) (inverseColumns_poly h)

theorem inverse_raw : ComputableInPolyTime inverse encMat encMat :=
  inverse_poly (A := fun A : Mat => A) ComputableInPolyTime.id'

theorem runSolveQM {E : Type} (n : E → ℕ) (A : ∀ x, LDL.Square (n x))
    (v : ∀ x, Fin (n x) → ℚ) :
    Run (α := fun x => Fin (n x) → ℚ) (encProd encMat encVec)
      (fun x => (mat (A x),vec (v x))) encVec (fun _ => vec)
      (fun x => CritFPTAS.KLA.solveQM (n x) (A x) (v x)) :=
  Run.of_value ⟨_,solveLinear_raw,fun x => solveLinear_val (A x) (v x)⟩

theorem runInvQM {E : Type} (n : E → ℕ) (A : ∀ x, LDL.Square (n x)) :
    Run (α := fun x => LDL.Square (n x)) encMat (fun x => mat (A x))
      encMat (fun _ => mat) (fun x => CritFPTAS.KLA.invQM (n x) (A x)) :=
  Run.of_value ⟨inverse,inverse_raw,fun x => inverse_val (A x)⟩

theorem realizeInverse {E X : Type} {n : E → ℕ} {A : ∀ x, LDL.Square (n x)}
    {e : X ↪ List Bool} {ρ : E → X}
    (h : Realize e ρ encMat (fun x => mat (A x))) :
    Realize e ρ encMat (fun x => mat (CritFPTAS.KLA.invQ (n x) (A x))) := by
  obtain ⟨p,hp,he⟩ := h.post inverse_raw
  exact ⟨p,hp,fun x => (he x).trans (inverse_eq (A x))⟩

#print axioms Elim.down_poly
#print axioms Elim.up_poly
#print axioms Elim.sweep_poly
#print axioms solveLinear_raw
#print axioms inverse_poly
#print axioms inverse_raw
#print axioms runSolveQM
#print axioms runInvQM
#print axioms realizeInverse

end FPTASBoth.LA

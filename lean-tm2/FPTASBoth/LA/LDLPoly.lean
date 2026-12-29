import FPTASBoth.LA.LDLSize
import FPTASBoth.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-! Uniform exact LDL, including the lifted vector on failure. The count of
each pass is the length of the outer input list. The time bound holds even
on ragged inputs. Correctness for the original mirror is independent of
the budget and does not require symmetry, invertibility or positive pivots. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS.KLA (LDLRes ldlQ ldlQM)

namespace FPTASBoth.LA.LDL

section Steps

variable {X : Type} {e : X ↪ List Bool} {A : X → Mat} {v : X → Vec}
    {j : X → ℕ} {o : X → Out}

theorem depth_poly (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => depth (A z)) e encUnary :=
  unary_sub' (length_list' hA) (const 1)

theorem pivot_poly (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => pivot (A z)) e encRat :=
  readM_poly hA (const 0) (const 0)

theorem multipliers_poly (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => multipliers (A z)) e encVec := by
  have h := hA.comp (ComputableInPolyTime.fst e encUnary)
  have hi := unary_add' (ComputableInPolyTime.snd e encUnary) (const 1)
  exact tab_poly (f := fun z i => readM (A z) (i+1) 0 / pivot (A z)) (depth_poly hA)
    (rat_div' (readM_poly h hi (const 0)) (pivot_poly h))

theorem reduce_poly (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => reduce (A z)) e encMat := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have h := hA.comp hz.fst'
  have hi := unary_add' hz.snd' (const 1)
  have hj := unary_add' (ComputableInPolyTime.snd (encProd e encUnary) encUnary) (const 1)
  have hm := rat_div' (readM_poly h hi (const 0)) (pivot_poly h)
  exact tabMat_poly (f := fun z i j =>
    readM (A z) (i+1) (j+1) - readM (A z) (i+1) 0 / pivot (A z) * readM (A z) 0 (j+1))
    (depth_poly hA) (depth_poly hA)
    (rat_sub' (readM_poly h hi hj) (rat_mul' hm (readM_poly h (const 0) hj)))

theorem lower_poly (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => lower (A z)) e encMat :=
  ComputableInPolyTime.ite (rat_lt' (pivot_poly hA) (const 0)) (const []) (reduce_poly hA)

theorem border_poly (hv : ComputableInPolyTime v e encVec)
    (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => border (v z) (A z)) e encMat := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  have hn := length_list' hv
  have ht := listTabulate (g := fun z i => readV (v z) i :: row (A z) i) hn
    ((cons encRat).comp ((readV_poly (hv.comp hz) hi).prod (row_poly (hA.comp hz) hi)))
  have h0 := (cons encRat).comp ((const 1).prod (zeroVec_poly hn))
  exact (cons encVec).comp (h0.prod ht)

theorem offDiag_poly (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => offDiag (A z)) e (encSilentOption encUnary) := by
  have h := hA.comp (ComputableInPolyTime.fst e encUnary)
  have hj := unary_add' (ComputableInPolyTime.snd e encUnary) (const 1)
  exact findWithInput (test := fun z i => !decide (readM (A z) 0 (i+1) = 0))
    (unary_range' (depth_poly hA))
    (bool_not.comp ((readM_poly h (const 0) hj).decide_eq' (const 0)))

theorem witness_poly (hA : ComputableInPolyTime A e encMat)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun z => witness (A z) (j z)) e encVec := by
  have hs := unary_add' hj (const 1)
  have ha := readM_poly hA (const 0) hs
  have hc := readM_poly hA hs hs
  have h0 := rat_sub' (rat_sub' (const 0) (rat_div' hc (rat_add' ha ha))) ha
  exact (cons encRat).comp (h0.prod (unitVec_poly (depth_poly hA) hj))

theorem negative_poly (hv : ComputableInPolyTime v e encVec) :
    ComputableInPolyTime (fun z => (false,([] : Mat),v z)) e encOut :=
  (const false).prod ((const ([] : Mat)).prod hv)

theorem extend_poly (hA : ComputableInPolyTime A e encMat)
    (ho : ComputableInPolyTime o e encOut) :
    ComputableInPolyTime (fun z => extend (A z) (o z)) e encOut := by
  have hv := ho.snd'.snd'
  have hp := pivot_poly hA
  have hL := border_poly (multipliers_poly hA) ho.snd'.fst'
  have hD := (cons encRat).comp (hp.prod hv)
  have hx := rat_div' (rat_sub' (const 0) (pivotDot_poly hA hv)) hp
  exact ComputableInPolyTime.ite ho.fst' ((const true).prod (hL.prod hD))
    (negative_poly ((cons encRat).comp (hx.prod hv)))

theorem restore_poly (hA : ComputableInPolyTime A e encMat)
    (ho : ComputableInPolyTime o e encOut) :
    ComputableInPolyTime (fun z => restore (A z) (o z)) e encOut := by
  have hp := pivot_poly hA
  have hn := depth_poly hA
  have hng := negative_poly ((cons encRat).comp ((const 1).prod (zeroVec_poly hn)))
  have hf := offDiag_poly hA
  have hw := negative_poly (witness_poly hA (optionGetDWithInput hf (const 0)))
  have hex := extend_poly hA ho
  exact ComputableInPolyTime.ite ((length_list' hA).decide_eq' (const 0)) (const seed)
    (ComputableInPolyTime.ite (rat_lt' hp (const 0)) hng
      (ComputableInPolyTime.ite (hp.decide_eq' (const 0))
        (ComputableInPolyTime.ite (optionIsSome hf) hw hex) hex))

theorem down_poly : ComputableInPolyTime down encState encState := by
  have hs : ComputableInPolyTime (fun s : State => s) encState encState :=
    ComputableInPolyTime.id'
  have ht := (cons encMat).comp (hs.fst'.prod hs.snd'.fst')
  exact (lower_poly hs.fst').prod (ht.prod (const seed))

theorem up_poly : ComputableInPolyTime up encState encState := by
  have hs : ComputableInPolyTime (fun s : State => s) encState encState :=
    ComputableInPolyTime.id'
  have ht := hs.snd'.fst'
  have htop := listGetDWithInput ht (const 0) []
  exact (const ([] : Mat)).prod (((listTail encMat).comp ht).prod
    (restore_poly htop hs.snd'.snd'))

theorem square_poly : ComputableInPolyTime square encMat encMat := by
  have hn := length_list encVec
  have hz := ComputableInPolyTime.fst (encProd encMat encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd encMat encUnary) encUnary
  exact tabMat_poly (f := readM) hn hn (readM_poly hz.fst' hz.snd' hj)

end Steps

/-- A single polynomial-time program for every dimension, with no promise
on the raw data. -/
theorem solve_poly : ComputableInPolyTime solve encMat encOut := by
  obtain ⟨b,hb,h⟩ := uniform_bound
  have hi : ComputableInPolyTime (fun A => start (square A) []) encMat encState :=
    square_poly.prod ((const ([] : Stack)).prod (const seed))
  have hn := length_list encVec
  have hd : ComputableInPolyTime (fun A => descend A.length (square A) []) encMat encState :=
    ComputableInPolyTime.iterate hn hi down_poly hb (fun A => (h A).1)
  have hu : ComputableInPolyTime (fun A => sweep A.length (square A) []) encMat encState :=
    ComputableInPolyTime.iterate hn hd up_poly hb (fun A => (h A).2)
  exact hu.snd'.snd'

variable {E X : Type} {e : X ↪ List Bool} {ρ : E → X} {d : E → ℕ} {S : ∀ x, Square (d x)}

theorem realize (hS : Realize e ρ encMat (fun x => mat (S x))) :
    Realize e ρ encOut (fun x => pack (ldlQ (d x) (S x))) := by
  obtain ⟨p,hp,he⟩ := hS.post solve_poly
  exact ⟨p,hp,fun x => (he x).trans (solve_eq (S x))⟩

theorem run (n : E → ℕ) (A : ∀ x, Square (n x)) :
    Run (α := fun x => LDLRes (n x)) encMat (fun x => mat (A x))
      encOut (fun _ => pack) (fun x => ldlQM (n x) (A x)) :=
  Run.of_value ⟨solve,solve_poly,fun x => solve_val (A x)⟩

theorem run_of_realize (hS : Realize e ρ encMat (fun x => mat (S x))) :
    Run (α := fun x => LDLRes (d x)) e ρ encOut (fun _ => pack)
      (fun x => ldlQM (d x) (S x)) :=
  (run d S).changeInput hS

#print axioms down_poly
#print axioms up_poly
#print axioms solve_poly
#print axioms realize
#print axioms run
#print axioms run_of_realize

end FPTASBoth.LA.LDL

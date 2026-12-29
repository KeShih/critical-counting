import FPTASBoth.HardLocalTable
import FPTASBoth.HardProblemRead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Residual membership from an arbitrary packed trial report.
The ordered list of earlier slots depends on the selected permutation and
position. Its evaluation still reads the graph at the actual current vertex
and predecessor. The two scans impose no length or uniqueness assumption. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem Letter TrialReport MoveType)
open CritFPTAS.EngA (memSM_val slotM_val)
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (anyL_val eqC_val flatMapL_val)

namespace FPTASBoth.HardInput.Local
open Keys (Reading Move encReading encMove packLetter packMove packReading packReport)
open Problem (Raw encRaw Flag encFlag pack flag slot slot_eq slotPoly member member_eq memberPoly)

variable {d n : ℕ}

abbrev Report := List Reading
abbrev encReport := encList encReading

def arrival (p : Option ℕ) : Flag := (p.isSome,p.getD 0)

theorem arrival_eq (p : Option (Fin n)) : arrival (p.map Fin.val) = flag p := by
  cases p <;> rfl

def before (ℓ : Letter d) : List ℕ :=
  ((List.finRange d).filter fun j => decide (j < ℓ.2)).map fun j => (ℓ.1 j).val

def earlier (d : ℕ) (g : Raw) (p : Option ℕ) (v i : ℕ) : List ℕ :=
  (letterAt (before (d := d)) [] i).flatMap fun j =>
    let u := slot g v (arrival p) j
    if u.1 then [u.2] else []

def emptyAt (z : ℕ) (a : Reading) : Bool := decide (a = (z,none))

def deleted (d : ℕ) (g : Raw) (z : ℕ) (a : Reading) : Bool :=
  a.2.elim false fun m => decide (z ∈ earlier d g m.1 a.1 m.2)

def residual (d : ℕ) (g : Raw) (o : Report) (z : ℕ) : Bool :=
  member g z && o.any (emptyAt z) && !(o.any (deleted d g z))

section Spec
variable (P : DirectedProblem (Fin n) d) (o : TrialReport (Fin n) d) (z : Fin n)

/-- The slot list retains its original order and multiplicities. -/
theorem earlier_eq (p : Option (Fin n)) (v : Fin n) (ℓ : Letter d) :
    earlier d (Problem.pack P) (p.map Fin.val) v.val (packLetter ℓ) =
      (CritFPTAS.CITN.earlierL P p v ℓ).map Fin.val := by
  rw [earlier,letterAt_eq,arrival_eq,before,CritFPTAS.CITN.earlierL,
    List.filterMap_eq_flatMap_toList,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  rw [slot_eq]
  cases P.slots v p (ℓ.1 j) <;> rfl

theorem earlierM_eq (p : Option (Fin n)) (v : Fin n) (ℓ : Letter d) :
    earlier d (Problem.pack P) (p.map Fin.val) v.val (packLetter ℓ) =
      (CritFPTAS.CITNM.earlierLM P p v ℓ).val.map Fin.val := by
  rw [earlier_eq]
  apply congrArg (List.map Fin.val)
  simp only [CritFPTAS.CITNM.earlierLM,CritFPTAS.CITN.earlierL,val_bind,
    filterL_val,flatMapL_val,ltN_val,List.filterMap_eq_flatMap_toList]
  have h : ((List.finRange d).filter fun j => decide (j.val < ℓ.2.val)) =
      (List.finRange d).filter fun j => decide (j < ℓ.2) := rfl
  rw [h]
  apply List.flatMap_congr
  intro j _
  simp only [slotM_val]
  cases P.slots v p (ℓ.1 j) <;> rfl

theorem emptyAt_eq (a : Fin n × Option (MoveType (Fin n) d)) :
    emptyAt z.val (packReading a) = decide (a = (z,none)) := by
  rcases a with ⟨v,_ | m⟩ <;> simp [emptyAt,packReading,Fin.val_inj]

theorem deleted_iff (a : Fin n × Option (MoveType (Fin n) d)) :
    deleted d (Problem.pack P) z.val (packReading a) = true ↔
      ∃ m : MoveType (Fin n) d, a.2 = some m ∧ z ∈ P.earlierAt a.1 m.1 m.2 := by
  rcases a with ⟨v,_ | m⟩
  · simp [deleted,packReading]
  · simp only [deleted,packReading,Option.map_some,Option.elim_some,packMove,earlier_eq,
      decide_eq_true_eq,Problem.mem_vals,Option.some.injEq,exists_eq_left']
    exact CritFPTAS.CITN.N.kcol_split_mem_earlierL P ⟨∅,v,m.1⟩ m.2 z

theorem residual_eq :
    residual d (Problem.pack P) (packReport o) z.val = decide (z ∈ P.decodeR o) := by
  rw [Bool.eq_iff_iff]
  simp only [residual,member_eq,packReport,List.any_map,Function.comp_def,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true,emptyAt_eq,deleted_iff,
    decide_eq_true_eq,exists_eq_right,DirectedProblem.decodeR,Finset.mem_sdiff,
    Finset.mem_filter,P.mem_delSet]

theorem residualM_eq :
    residual d (Problem.pack P) (packReport o) z.val = (CritFPTAS.MSARun.inRM P o z).val := by
  simp only [residual,member_eq,packReport,List.any_map,Function.comp_def,emptyAt_eq,
    CritFPTAS.MSARun.inRM,val_bind,val_pure,memSM_val,anyL_val,eqC_val]
  refine congrArg (fun b => decide (z ∈ P.S) &&
    (o.any fun a => decide (a = (z,none))) && !b) ?_
  apply List.any_congr rfl
  rintro ⟨v,_ | m⟩
  · rfl
  · simp only [deleted,packReading,Option.map_some,Option.elim_some,packMove,
      earlierM_eq,val_bind,anyL_val,eqC_val]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Problem.mem_vals,List.any_eq_true]
    simp only [decide_eq_true_eq,exists_eq_right]

end Spec

section Poly
variable {X : Type} {e : X ↪ List Bool} {g : X → Raw} {o : X → Report}
    {p : X → Option ℕ} {z v i : X → ℕ} {a : X → Reading}

theorem arrivalPoly (hp : ComputableInPolyTime p e (encSilentOption encUnary)) :
    ComputableInPolyTime (fun x => arrival (p x)) e encFlag :=
  (optionIsSome hp).prod (optionGetDWithInput hp (const 0))

theorem earlierPoly (d : ℕ) (hg : ComputableInPolyTime g e encRaw)
    (hp : ComputableInPolyTime p e (encSilentOption encUnary))
    (hv : ComputableInPolyTime v e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => earlier d (g x) (p x) (v x) (i x)) e (encList encUnary) := by
  have hjs := letterAtPoly (enc := encList encUnary) (before (d := d)) [] hi
  have hx := ComputableInPolyTime.fst e encUnary
  have hu := slotPoly (hg.comp hx) (hv.comp hx) ((arrivalPoly hp).comp hx)
    (ComputableInPolyTime.snd e encUnary)
  exact flatMapWithInput (f := fun x j =>
    let u := slot (g x) (v x) (arrival (p x)) j
    if u.1 then [u.2] else []) hjs
    (ComputableInPolyTime.ite hu.fst' (cons' hu.snd' (const [])) (const []))

theorem emptyAtPoly (hz : ComputableInPolyTime z e encUnary)
    (ha : ComputableInPolyTime a e encReading) :
    ComputableInPolyTime (fun x => emptyAt (z x) (a x)) e encBool :=
  ha.decide_eq' (hz.prod (const none))

theorem deletedPoly (d : ℕ) (hg : ComputableInPolyTime g e encRaw)
    (hz : ComputableInPolyTime z e encUnary) (ha : ComputableInPolyTime a e encReading) :
    ComputableInPolyTime (fun x => deleted d (g x) (z x) (a x)) e encBool := by
  have hx := ComputableInPolyTime.fst e encMove
  have hm := ComputableInPolyTime.snd e encMove
  exact optionElimWithInput
    (body := fun x (m : Move) => decide (z x ∈ earlier d (g x) m.1 (a x).1 m.2))
    ha.snd' (const false)
    (decide_mem (earlierPoly d (hg.comp hx) hm.fst' (ha.fst'.comp hx) hm.snd') (hz.comp hx))

theorem residualPoly (d : ℕ) (hg : ComputableInPolyTime g e encRaw)
    (ho : ComputableInPolyTime o e encReport) (hz : ComputableInPolyTime z e encUnary) :
    ComputableInPolyTime (fun x => residual d (g x) (o x) (z x)) e encBool := by
  have hx := ComputableInPolyTime.fst e encReading
  have ha := ComputableInPolyTime.snd e encReading
  have hn := anyWithInput (test := fun x => emptyAt (z x)) ho (emptyAtPoly (hz.comp hx) ha)
  have hd := anyWithInput (test := fun x => deleted d (g x) (z x)) ho
    (deletedPoly d (hg.comp hx) (hz.comp hx) ha)
  exact bool_and' (bool_and' (memberPoly hg hz) hn) (bool_not.comp hd)

end Poly

#print axioms earlier_eq
#print axioms earlierM_eq
#print axioms earlierPoly
#print axioms residual_eq
#print axioms residualM_eq
#print axioms residualPoly
end FPTASBoth.HardInput.Local

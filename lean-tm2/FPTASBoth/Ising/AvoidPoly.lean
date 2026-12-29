import FPTASBoth.Ising.AvoidSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! Polynomial-time avoidance with a single program for all dimensions, mask
lengths and step counts. The runtime bound holds on every raw input. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Avoid

abbrev encFlags := encList encBool
abbrev encMasked := encProd encMat encFlags
abbrev encCell := encProd encBool encRat

theorem termPoly :
    ComputableInPolyTime term (encProd encRat encCell) encRat := by
  have hx := ComputableInPolyTime.fst encRat encCell
  have hy := ComputableInPolyTime.snd encRat encCell
  exact rat_mul' hx (ComputableInPolyTime.ite hy.fst' (const 0) hy.snd')

theorem stepPoly :
    ComputableInPolyTime (fun z : Masked × Vec => step z.1 z.2)
      (encProd encMasked encVec) encVec := by
  have hp := ComputableInPolyTime.fst encMasked encVec
  have hv := ComputableInPolyTime.snd encMasked encVec
  have hzip := (ComputableInPolyTime.zip encBool encRat).comp (hp.snd'.prod hv)
  have hc := ComputableInPolyTime.fst (encList encCell) encVec
  have hr := ComputableInPolyTime.snd (encList encCell) encVec
  have hd := rat_sum.comp ((ComputableInPolyTime.map termPoly).comp
    ((ComputableInPolyTime.zip encRat encCell).comp (hr.prod hc)))
  exact mapWith hd hzip hp.fst'

theorem initPoly : ComputableInPolyTime init encMat encVec :=
  ComputableInPolyTime.map (show ComputableInPolyTime
    (fun _ : Vec => (1 : ℚ)) encVec encRat from const 1)

theorem capPoly :
    ComputableInPolyTime (fun z : Masked × ℕ => cap z.1.1 z.2)
      (encProd encMasked encUnary) encUnary := by
  have hM := (ComputableInPolyTime.fst encMasked encUnary).fst'
  have hk := ComputableInPolyTime.snd encMasked encUnary
  have hn := length_list' hM
  have hL := (encoding_length encMat).comp hM
  have ha := unary_add' (unary_add' hn (unary_mul' (const 3) hL)) (const 3)
  have hb := unary_add' (unary_mul' hk ha) (const 2)
  have hc := unary_add' (unary_mul' (const 2) hb) (const 3)
  exact unary_mul' hn (unary_add' (unary_mul' (const 2) hc) (const 1))

theorem tablePoly :
    ComputableInPolyTime (fun z : Masked × ℕ => table z.1 z.2)
      (encProd encMasked encUnary) encVec := by
  have hp := ComputableInPolyTime.fst encMasked encUnary
  have hk := ComputableInPolyTime.snd encMasked encUnary
  exact iterateWith (step := step) hp hk (initPoly.comp hp.fst') stepPoly
    capPoly.polyBounded (fun z _ hi => table_length_bound z.1 hi)

variable {A : Type} {eA : A ↪ List Bool}

theorem massPoly {p : A → Masked} {root : A → Bool} {i h : A → ℕ}
    (hp : ComputableInPolyTime p eA encMasked)
    (hx : ComputableInPolyTime root eA encBool)
    (hi : ComputableInPolyTime i eA encUnary) (hh : ComputableInPolyTime h eA encUnary) :
    ComputableInPolyTime (fun a => mass (p a) (root a) (i a) (h a)) eA encRat := by
  have ht := tablePoly.comp (hp.prod (unary_sub' hh (const 2)))
  have hb := listGetDWithInput hp.snd' hi false
  have hv := listGetDWithInput ht hi 0
  exact ComputableInPolyTime.ite (unary_lt' hh (const 1)) (const 0)
    (ComputableInPolyTime.ite hx (const 0)
      (ComputableInPolyTime.ite (unary_lt' hh (const 2)) (const 1)
        (ComputableInPolyTime.ite hb (const 0) hv)))

abbrev Problem := Masked × Bool × ℕ × ℕ
abbrev encProblem := encProd encMasked (encProd encBool (encProd encUnary encUnary))

theorem problemPoly :
    ComputableInPolyTime (fun z : Problem => mass z.1 z.2.1 z.2.2.1 z.2.2.2)
      encProblem encRat := by
  have hz : ComputableInPolyTime (fun z : Problem => z) encProblem encProblem :=
    ComputableInPolyTime.id'
  exact massPoly hz.fst' hz.snd'.fst' hz.snd'.snd'.fst' hz.snd'.snd'.snd'

section Frozen

variable {U I : Type} [DecidableEq U] [DecidableEq I]
  {eU : U ↪ List Bool} {eI : I ↪ List Bool}

/-- The list of forbidden vertices may have repetitions. The caller gives
the dart codes, head codes and rows of the turn matrix in the same order. -/
def frozen (M : Mat) (darts : List I) (heads : List U) (x : U) (b : I) (h : ℕ)
    (blocked : List U) : ℚ :=
  mass (M,heads.map (fun y => decide (y ∈ blocked))) (decide (x ∈ blocked)) (darts.idxOf b) h

theorem frozenPoly {M : A → Mat} {ds : A → List I} {heads : A → List U}
    {x : A → U} {b : A → I} {h : A → ℕ} {blocked : A → List U}
    (hM : ComputableInPolyTime M eA encMat)
    (hd : ComputableInPolyTime ds eA (encList eI))
    (hy : ComputableInPolyTime heads eA (encList eU))
    (hx : ComputableInPolyTime x eA eU)
    (hb : ComputableInPolyTime b eA eI)
    (hh : ComputableInPolyTime h eA encUnary)
    (hf : ComputableInPolyTime blocked eA (encList eU)) :
    ComputableInPolyTime (fun a =>
      frozen (M a) (ds a) (heads a) (x a) (b a) (h a) (blocked a)) eA encRat := by
  have htest := decide_mem (ComputableInPolyTime.fst (encList eU) eU)
    (ComputableInPolyTime.snd (encList eU) eU)
  exact massPoly (hM.prod (mapWith htest hf hy)) (decide_mem hf hx)
    (idxOfWithInput hd hb) hh

variable {V D : Type} [DecidableEq V] [DecidableEq D] [Fintype D]

theorem idxOf_code {c : D → I} (hc : Function.Injective c) (ds : List D) (a : D) :
    (ds.map c).idxOf (c a) = ds.idxOf a := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    have hb : (c b == c a) = (b == a) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,hc.eq_iff]
    simp only [List.map_cons,List.idxOf_cons,hb,ih]

theorem frozen_eq (N : TurnNet V D ℚ) {ds : List D}
    (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D) (h : ℕ)
    {c : D → I} (hc : Function.Injective c) (v : V → U)
    {H : Finset V} {blocked : List U} (hH : ∀ y, v y ∈ blocked ↔ y ∈ H) :
    frozen (matOf N ds) (ds.map c) (ds.map fun b => v (N.head b))
        (v x) (c b₀) h blocked = avoidMassDP N ds x b₀ h H := by
  rw [frozen,idxOf_code hc,List.map_map]
  have he (y : V) : decide (v y ∈ blocked) = decide (y ∈ H) :=
    decide_eq_decide.mpr (hH y)
  simp only [Function.comp_def,he]
  exact mass_eq N hnd hds x b₀ h H

end Frozen

#print axioms stepPoly
#print axioms tablePoly
#print axioms problemPoly
#print axioms frozenPoly
#print axioms frozen_eq

end FPTASBoth.Ising.Avoid

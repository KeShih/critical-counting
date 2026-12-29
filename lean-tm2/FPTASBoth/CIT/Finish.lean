import FPTASBoth.CIT.Compute

/-! One uniform program for both table constructions. Iterate over exactly
the layers below the horizon, then exactly the keys in each enumerated list.
Neither dimension uses a table of a priori graphs or per-input machines. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
namespace FPTASBoth.HardInput.CIT.Call

variable {E A B : Type} {d : ℕ} {e : A ↪ List Bool} {σ : E → A} {y : E → Call d}

def param (p : Prec) (a : Call d) := mkPar p a.n a.h a.η
def cuts (p : Prec) (a : Call d) := citCuts a.P (a.param p) a.h
def width (p : Prec) (a : Call d) := widthOf a.P (a.cuts p) a.h
def core (p : Prec) (a : Call d) (j : ℕ) (k : TKey (Fin a.n) d) :=
  LA.mat (coreOf a.P a.T a.S (a.param p) a.h (a.cuts p) (a.width p) j k)
def layer (p : Prec) (a : Call d) (j : ℕ) :=
  (a.keys j).map fun k => (Keys.packKey k,a.core p j k)
def allEntries (p : Prec) (a : Call d) := (List.range a.h).flatMap (a.layer p)
abbrev encEntries := encList (encProd Keys.encKey LA.encMat)

theorem answer_eq (p : Prec) (a : Call d) :
    answer p a = (a.width p,a.allEntries p,LA.unitVec (a.width p) 0,LA.unitVec (a.width p) 0) := by
  have hall : a.allEntries p = (List.range a.h).flatMap (fun j => layer p a j) := rfl
  simp only [answer,citN,Fintype.card_fin]
  simp only [Store.obj,citNP,mkObj,List.map_flatMap,List.map_map,
    Function.comp_def,LA.unitVec,LA.tab_eq,decide_eq_true_eq,
    hall,layer,keys,core,coreOf,width,cuts,param,Store.matrix,LA.mat,LA.vec]
  rfl

theorem lift_layer {b : B ↪ List Bool} {f : E → B} (hf : Realize e σ b f) :
    Realize (encProd e encUnary) (atLayer σ y) b (fun z => f z.1.1) := by
  obtain ⟨_,hu,he⟩ := hf
  exact ⟨_,hu.comp (ComputableInPolyTime.fst e encUnary),fun z => he z.1.1⟩

theorem lift_entry {b : B ↪ List Bool} {f : Layer y → B}
    (hf : Realize (encProd e encUnary) (atLayer σ y) b f) :
    Realize (encProd (encProd e encUnary) Keys.encKey) (atEntry σ y) b (fun w => f w.1) := by
  obtain ⟨_,hu,he⟩ := hf
  exact ⟨_,hu.comp (ComputableInPolyTime.fst (encProd e encUnary) Keys.encKey),fun w => he w.1⟩

variable (hd : 1 ≤ d) (p : Prec) (g : Programs e σ y)
include hd g

theorem width_program :
    Realize e σ encUnary (fun x => (y x).width p) :=
  width_realize hd p (fun x => (y x).P) g.graph g.horizon g.magnitude

theorem core_program :
    Realize (encProd (encProd e encUnary) Keys.encKey) (atEntry σ y) LA.encMat
      (fun w => (y w.1.1.1).core p w.1.1.2 w.2.1) := by
  have ht : Realize (encProd e encUnary) (atLayer σ y) encUnary (fun z => z.1.2) :=
    ⟨_,ComputableInPolyTime.snd e encUnary,fun _ => rfl⟩
  have hc : Realize (encProd e encUnary) (atLayer σ y) encUnary
      (fun z => ((y z.1.1).keys z.1.2).length) := by
    obtain ⟨_,hu,he⟩ := g.support
    exact ⟨_,length_list' hu,fun z => by rw [he,List.length_map]⟩
  exact core_realize hd p (fun w : Entry y => (y w.1.1.1).P)
    (fun w => (y w.1.1.1).T) (fun w => (y w.1.1.1).S) (fun w => w.2.1)
    (lift_entry (lift_layer g.graph)) (lift_entry (lift_layer g.horizon))
    (lift_entry (lift_layer g.magnitude)) (lift_entry ht)
    (lift_entry (lift_layer (width_program hd p g))) (lift_entry hc)
    ⟨_,ComputableInPolyTime.snd (encProd e encUnary) Keys.encKey,fun _ => rfl⟩ g.law

theorem layer_program :
    Realize (encProd e encUnary) (atLayer σ y) encEntries
      (fun z => (y z.1.1).layer p z.1.2) := by
  obtain ⟨_,hu,he⟩ := g.support
  obtain ⟨v,hv,ev⟩ := core_program hd p g
  have hk := ComputableInPolyTime.snd (encProd e encUnary) Keys.encKey
  refine ⟨_,mapWithInput (f := fun a k => (k,v (a,k))) hu (hk.prod hv),?_⟩
  intro z
  simp only [he,layer,List.map_map,Function.comp_def]
  exact List.map_congr_left fun k h => congrArg (Prod.mk (Keys.packKey k)) (ev ⟨z,k,h⟩)

theorem entries_program : Realize e σ encEntries (fun x => (y x).allEntries p) := by
  obtain ⟨_,hu,he⟩ := g.horizon
  obtain ⟨v,hv,ev⟩ := layer_program hd p g
  refine ⟨_,flatMapWithInput (f := fun a j => v (a,j)) (range.comp hu) hv,?_⟩
  intro x
  simp only [allEntries,Function.comp_def,he]
  apply List.flatMap_congr
  intro j hj
  exact ev ⟨(x,j),List.mem_range.mp hj⟩

theorem realize :
    Realize e σ Store.encObj (fun x => answer p (y x)) := by
  obtain ⟨_,hw,ew⟩ := width_program hd p g
  obtain ⟨_,he,ee⟩ := entries_program hd p g
  have hv := LA.unitVec_poly hw (const 0)
  exact ⟨_,hw.prod (he.prod (hv.prod hv)),fun x => by simp only [answer_eq,ew,ee]⟩

#print axioms realize
end FPTASBoth.HardInput.CIT.Call

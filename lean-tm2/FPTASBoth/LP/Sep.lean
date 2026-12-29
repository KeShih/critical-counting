import FPTASBoth.LP.SepCuts

/-! The exact separation oracle. Both the scalar violation count and each
coordinate of the returned point use all t layer tests and all t*m block
tests, followed by the value constraint. The count alone selects the option
constructor, so a violated system can return a point of zero norm. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT)
open CritFPTAS.LOPerc (Pt nH resP resB negInd negVec indV cutP cutB cutV sepQ)
namespace FPTASBoth.HardInput.Store.LP

namespace Sep

def gather (o : Obj) (t : ℕ) (p : ℕ → ℚ) (b : ℕ → ℕ → ℚ) (v : ℚ) : ℚ :=
  LA.sumQ t p + LA.sumQ t (fun j => LA.sumQ o.2.1.length (b j)) + v

def violations (o : Obj) (t : ℕ) (ε θ : ℚ) (x : List Mat) : ℚ :=
  gather o t (fun j => indicator (testP x j))
    (fun j i => indicator (testB o ε x j i)) (violated o t θ x)

def cell (o : Obj) (t : ℕ) (ε θ : ℚ) (x : List Mat) (k a b : ℕ) : ℚ :=
  gather o t
    (fun j => pCell k a b j (witness (width o) (testP x j)))
    (fun j i => bCell o k a b j i (witness o.1 (testB o ε x j i)))
    (violated o t θ x * vCell o t k a b)

def direction (o : Obj) (t : ℕ) (ε θ : ℚ) (x : List Mat) : List Mat :=
  (List.range t).map fun k => LA.tabMat (width o) (width o) (cell o t ε θ x k)

section Spec
variable {n d : ℕ} (o : ObjRepT (Fin n) d) (t : ℕ) (ε θ : ℚ) (x : Pt o t)

theorem gather_eq (p : ℕ → ℚ) (b : ℕ → ℕ → ℚ) (v : ℚ) :
    gather (obj o) t p b v =
      (∑ j : Fin t, p j.val) + (∑ j : Fin t, ∑ i : Fin o.ent.length, b j.val i.val) + v := by
  simp only [gather,count_eq,LA.sumQ_eq]

theorem violations_eq :
    violations (obj o) t ε θ (List.ofFn fun k => matrix (x k)) =
      (∑ j, negInd (resP o t x j)) + (∑ j, ∑ i, negInd (resB o t ε x j i)) + indV o t θ x := by
  simp only [violations,gather_eq,testP_eq o t x,testB_eq o t x,indicator_eq,violated_eq o t x]

theorem cell_eq (k : Fin t) (a b : Fin (nH o)) :
    cell (obj o) t ε θ (List.ofFn fun i => matrix (x i)) k.val a.val b.val =
      (∑ j, cutP o t j (negVec (resP o t x j)) k a b) +
      (∑ j, ∑ i, cutB o t j i (negVec (resB o t ε x j i)) k a b) +
      indV o t θ x * cutV o t k a b := by
  have hr : (obj o).1 = o.r := rfl
  simp only [cell,gather_eq,width_eq,hr,testP_eq o t x,testB_eq o t x,witness_eq,
    pCell_eq o t,bCell_eq o t,vCell_eq o t,violated_eq o t x]

theorem direction_eq :
    direction (obj o) t ε θ (List.ofFn fun k => matrix (x k)) =
      List.ofFn fun k : Fin t =>
        matrix (r := nH o) (fun a b =>
          (∑ j, cutP o t j (negVec (resP o t x j)) k a b) +
          (∑ j, ∑ i, cutB o t j i (negVec (resB o t ε x j i)) k a b) +
          indV o t θ x * cutV o t k a b) := by
  simp only [direction,width_eq,LA.range_eq,LA.tabMat_eq,cell_eq o t ε θ x] <;> rfl

end Spec

section Poly
variable {X : Type} {e : X ↪ List Bool} {o : X → Obj} {x : X → List Mat}
  {t k a b : X → ℕ} {ε θ : X → ℚ}

theorem gather_poly {p : X → ℕ → ℚ} {f : X → ℕ → ℕ → ℚ} {v : X → ℚ}
    (ho : ComputableInPolyTime o e encObj) (ht : ComputableInPolyTime t e encUnary)
    (hp : ComputableInPolyTime (fun z : X × ℕ => p z.1 z.2) (encProd e encUnary) encRat)
    (hf : ComputableInPolyTime (fun z : (X × ℕ) × ℕ => f z.1.1 z.1.2 z.2)
      (encProd (encProd e encUnary) encUnary) encRat)
    (hv : ComputableInPolyTime v e encRat) :
    ComputableInPolyTime (fun z => gather (o z) (t z) (p z) (f z) (v z)) e encRat := by
  have hm := (length_list' ho.snd'.fst').comp (ComputableInPolyTime.fst e encUnary)
  have hb := LA.sumQ_poly (f := fun z : X × ℕ => f z.1 z.2) hm hf
  exact rat_add' (rat_add' (LA.sumQ_poly (f := p) ht hp)
    (LA.sumQ_poly (f := fun z j => LA.sumQ (o z).2.1.length (f z j)) ht hb)) hv

theorem violations_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary)
    (hε : ComputableInPolyTime ε e encRat) (hθ : ComputableInPolyTime θ e encRat)
    (hx : ComputableInPolyTime x e (encList encM)) :
    ComputableInPolyTime (fun z => violations (o z) (t z) (ε z) (θ z) (x z)) e encRat := by
  have hu := ComputableInPolyTime.fst e encUnary
  have hj := ComputableInPolyTime.snd e encUnary
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hi := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  exact gather_poly (p := fun z j => indicator (testP (x z) j))
    (f := fun z j i => indicator (testB (o z) (ε z) (x z) j i)) ho ht
    (indicator_poly (testP_poly (hx.comp hu) hj))
    (indicator_poly (testB_poly (ho.comp hz.fst') (hε.comp hz.fst') (hx.comp hz.fst')
      hz.snd' hi))
    (violated_poly ho ht hθ hx)

theorem cell_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary)
    (hε : ComputableInPolyTime ε e encRat) (hθ : ComputableInPolyTime θ e encRat)
    (hx : ComputableInPolyTime x e (encList encM))
    (hk : ComputableInPolyTime k e encUnary) (ha : ComputableInPolyTime a e encUnary)
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun z => cell (o z) (t z) (ε z) (θ z) (x z) (k z) (a z) (b z))
      e encRat := by
  have hu := ComputableInPolyTime.fst e encUnary
  have hj := ComputableInPolyTime.snd e encUnary
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hi := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hp := witness_poly ((width_poly ho).comp hu) (testP_poly (hx.comp hu) hj)
  have hq := witness_poly (ho.fst'.comp hz.fst')
    (testB_poly (ho.comp hz.fst') (hε.comp hz.fst') (hx.comp hz.fst') hz.snd' hi)
  exact gather_poly
    (p := fun z j => pCell (k z) (a z) (b z) j (witness (width (o z)) (testP (x z) j)))
    (f := fun z j i => bCell (o z) (k z) (a z) (b z) j i
      (witness (o z).1 (testB (o z) (ε z) (x z) j i))) ho ht
    (pCell_poly (hk.comp hu) (ha.comp hu) (hb.comp hu) hj hp)
    (bCell_poly (ho.comp hz.fst') (hk.comp hz.fst') (ha.comp hz.fst') (hb.comp hz.fst')
      hz.snd' hi hq)
    (rat_mul' (violated_poly ho ht hθ hx) (vCell_poly ho ht hk ha hb))

theorem direction_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary)
    (hε : ComputableInPolyTime ε e encRat) (hθ : ComputableInPolyTime θ e encRat)
    (hx : ComputableInPolyTime x e (encList encM)) :
    ComputableInPolyTime (fun z => direction (o z) (t z) (ε z) (θ z) (x z))
      e (encList encM) := by
  have hw := (width_poly ho).comp (ComputableInPolyTime.fst e encUnary)
  have hz := ComputableInPolyTime.fst (encProd (encProd e encUnary) encUnary) encUnary
  have hb := ComputableInPolyTime.snd (encProd (encProd e encUnary) encUnary) encUnary
  have hs := hz.fst'.fst'
  exact listTabulate (g := fun z j =>
    LA.tabMat (width (o z)) (width (o z)) (cell (o z) (t z) (ε z) (θ z) (x z) j)) ht
    (LA.tabMat_poly (f := fun z : X × ℕ =>
      cell (o z.1) (t z.1) (ε z.1) (θ z.1) (x z.1) z.2) hw hw
      (cell_poly (ho.comp hs) (ht.comp hs) (hε.comp hs) (hθ.comp hs) (hx.comp hs)
        hz.fst'.snd' hz.snd' hb))

end Poly
end Sep

def separate (o : Obj) (t : ℕ) (ε θ : ℚ) (x : List Mat) : Option (List Mat) :=
  if 0 < Sep.violations o t ε θ x then some (Sep.direction o t ε θ x) else none

theorem separate_eq {n d : ℕ} (o : ObjRepT (Fin n) d) (t : ℕ) (ε θ : ℚ) (x : Pt o t) :
    separate (obj o) t ε θ (List.ofFn fun i => matrix (x i)) =
      (sepQ o t ε θ x).map fun a => List.ofFn fun i => matrix (a i) := by
  rw [separate,Sep.violations_eq o t ε θ x,Sep.direction_eq o t ε θ x]
  simp only [sepQ]
  split <;> rfl

theorem separate_poly {X : Type} {e : X ↪ List Bool} {o : X → Obj} {t : X → ℕ}
    {ε θ : X → ℚ} {x : X → List Mat}
    (ho : ComputableInPolyTime o e encObj) (ht : ComputableInPolyTime t e encUnary)
    (hε : ComputableInPolyTime ε e encRat) (hθ : ComputableInPolyTime θ e encRat)
    (hx : ComputableInPolyTime x e (encList encM)) :
    ComputableInPolyTime (fun z => separate (o z) (t z) (ε z) (θ z) (x z))
      e (encSilentOption (encList encM)) :=
  ite_decide (rat_lt' (const 0) (Sep.violations_poly ho ht hε hθ hx))
    ((optionSome (encList encM)).comp (Sep.direction_poly ho ht hε hθ hx)) (const none)

theorem separate_raw :
    ComputableInPolyTime
      (fun z : ((Obj × ℕ) × (ℚ × ℚ)) × List Mat =>
        separate z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2)
      (encProd (encProd (encProd encObj encUnary) (encProd encRat encRat)) (encList encM))
      (encSilentOption (encList encM)) := by
  have h := ComputableInPolyTime.fst
    (encProd (encProd encObj encUnary) (encProd encRat encRat)) (encList encM)
  have hx := ComputableInPolyTime.snd
    (encProd (encProd encObj encUnary) (encProd encRat encRat)) (encList encM)
  exact separate_poly h.fst'.fst' h.fst'.snd' h.snd'.fst' h.snd'.snd' hx

#print axioms Sep.violations_eq
#print axioms Sep.direction_eq
#print axioms separate_eq
#print axioms separate_poly
#print axioms separate_raw

end FPTASBoth.HardInput.Store.LP

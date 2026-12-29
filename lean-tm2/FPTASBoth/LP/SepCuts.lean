import FPTASBoth.LP.SepData
import FPTASBoth.LA.LDLPoly

/-! Exact LDL tests and all three kinds of separation coefficient. A
successful factorization contributes the zero direction with its original
width, even if the result also carries a nonzero diagonal. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT)
open CritFPTAS.KLA (LDLRes)
open CritFPTAS.LOPerc (Pt nH negInd negVec resP resB outerQ blkOuter cutP cutB cutV)
namespace FPTASBoth.HardInput.Store.LP.Sep

def testP (x : List Mat) (j : ℕ) : LA.LDL.Out := LA.LDL.solve (sym (layer x j))

def testB (o : Obj) (ε : ℚ) (x : List Mat) (j i : ℕ) : LA.LDL.Out :=
  LA.LDL.solve (sym (slack o ε x j i))

def indicator (z : LA.LDL.Out) : ℚ := if z.1 then 0 else 1

def witness (m : ℕ) (z : LA.LDL.Out) : Vec := if z.1 then LA.zeroVec m else z.2.2

def rankCell (y : Vec) (a b : ℕ) : ℚ := LA.readV y a * LA.readV y b

/-- The target layer is k. The tested constraint is on layer j. -/
def pCell (k a b j : ℕ) (y : Vec) : ℚ := if k = j then rankCell y a b else 0

def blockCell (o : Obj) (a b i : ℕ) (y : Vec) : ℚ :=
  if a / o.1 = i ∧ b / o.1 = i then rankCell y (a % o.1) (b % o.1) else 0

def previous (o : Obj) (k a b j : ℕ) (y : Vec) : ℚ :=
  if k + 1 = j then rankCell (pull o k y) a b else 0

def bCell (o : Obj) (k a b j i : ℕ) (y : Vec) : ℚ :=
  previous o k a b j y - (if k = j then blockCell o a b i y else 0)

def vCell (o : Obj) (t k a b : ℕ) : ℚ := previous o k a b t o.2.2.2

section Spec
variable {n d : ℕ} (o : ObjRepT (Fin n) d) (t : ℕ) (x : Pt o t)

theorem testP_eq (j : Fin t) :
    testP (List.ofFn fun k => matrix (x k)) j.val = LA.LDL.pack (resP o t x j) := by
  rw [testP,layer_eq o t x j,sym_eq,LA.LDL.solve_eq] <;> rfl

theorem testB_eq (ε : ℚ) (j : Fin t) (i : Fin o.ent.length) :
    testB (obj o) ε (List.ofFn fun k => matrix (x k)) j.val i.val =
      LA.LDL.pack (resB o t ε x j i) := by
  rw [testB,slack_eq o t x ε j i,sym_eq,LA.LDL.solve_eq] <;> rfl

theorem indicator_eq {m : ℕ} (z : LDLRes m) : indicator (LA.LDL.pack z) = negInd z := by
  cases z <;> rfl

theorem witness_eq {m : ℕ} (z : LDLRes m) :
    witness m (LA.LDL.pack z) = LA.vec (negVec z) := by
  cases z with
  | psd _ _ => exact LA.zeroVec_eq m
  | neg _ => rfl

theorem rankCell_eq {m : ℕ} (y : Fin m → ℚ) (a b : Fin m) :
    rankCell (LA.vec y) a.val b.val = outerQ y a b := by
  rw [rankCell,LA.readV_eq,LA.readV_eq] <;> rfl

theorem pCell_eq (k : Fin t) (a b : Fin (nH o)) (j : Fin t) (y : Fin (nH o) → ℚ) :
    pCell k.val a.val b.val j.val (LA.vec y) = cutP o t j y k a b := by
  simp only [pCell,rankCell_eq,cutP]

theorem blockCell_eq (a b : Fin (nH o)) (i : Fin o.ent.length) (y : Fin o.r → ℚ) :
    blockCell (obj o) a.val b.val i.val (LA.vec y) = blkOuter o i y a b := by
  change (if a.divNat.val = i.val ∧ b.divNat.val = i.val
      then rankCell (LA.vec y) a.modNat.val b.modNat.val else 0) = _
  simp only [Fin.val_inj,rankCell_eq,outerQ,blkOuter]

theorem bCell_eq (k : Fin t) (a b : Fin (nH o)) (j : Fin t)
    (i : Fin o.ent.length) (y : Fin o.r → ℚ) :
    bCell (obj o) k.val a.val b.val j.val i.val (LA.vec y) = cutB o t j i y k a b := by
  simp only [bCell,previous,blockCell_eq,pull_eq,rankCell_eq,cutB]

theorem vCell_eq (k : Fin t) (a b : Fin (nH o)) :
    vCell (obj o) t k.val a.val b.val = cutV o t k a b := by
  change previous (obj o) k.val a.val b.val t (LA.vec o.e) = _
  simp only [previous,pull_eq,rankCell_eq,cutV]

end Spec

section Poly
variable {X : Type} {e : X ↪ List Bool} {o : X → Obj} {x : X → List Mat} {ε : X → ℚ}
    {i j k a b t : X → ℕ} {r : X → LA.LDL.Out} {y : X → Vec}

theorem testP_poly (hx : ComputableInPolyTime x e (encList encM))
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun z => testP (x z) (j z)) e LA.LDL.encOut :=
  LA.LDL.solve_poly.comp (sym_poly (layer_poly hx hj))

theorem testB_poly (ho : ComputableInPolyTime o e encObj)
    (hε : ComputableInPolyTime ε e encRat) (hx : ComputableInPolyTime x e (encList encM))
    (hj : ComputableInPolyTime j e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => testB (o z) (ε z) (x z) (j z) (i z)) e LA.LDL.encOut :=
  LA.LDL.solve_poly.comp (sym_poly (slack_poly ho hε hx hj hi))

theorem indicator_poly (hr : ComputableInPolyTime r e LA.LDL.encOut) :
    ComputableInPolyTime (fun z => indicator (r z)) e encRat :=
  ComputableInPolyTime.ite hr.fst' (const 0) (const 1)

theorem witness_poly (ht : ComputableInPolyTime t e encUnary)
    (hr : ComputableInPolyTime r e LA.LDL.encOut) :
    ComputableInPolyTime (fun z => witness (t z) (r z)) e encV :=
  ComputableInPolyTime.ite hr.fst' (LA.zeroVec_poly ht) hr.snd'.snd'

theorem rankCell_poly (hy : ComputableInPolyTime y e encV)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun z => rankCell (y z) (a z) (b z)) e encRat :=
  rat_mul' (LA.readV_poly hy ha) (LA.readV_poly hy hb)

theorem pCell_poly (hk : ComputableInPolyTime k e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hy : ComputableInPolyTime y e encV) :
    ComputableInPolyTime (fun z => pCell (k z) (a z) (b z) (j z) (y z)) e encRat :=
  ite_decide (hk.decide_eq' hj) (rankCell_poly hy ha hb) (const 0)

theorem blockCell_poly (ho : ComputableInPolyTime o e encObj)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (hy : ComputableInPolyTime y e encV) :
    ComputableInPolyTime (fun z => blockCell (o z) (a z) (b z) (i z) (y z)) e encRat :=
  ite_decide (decide_and ((unary_div' ha ho.fst').decide_eq' hi)
    ((unary_div' hb ho.fst').decide_eq' hi))
    (rankCell_poly hy (unary_mod' ha ho.fst') (unary_mod' hb ho.fst')) (const 0)

theorem previous_poly (ho : ComputableInPolyTime o e encObj)
    (hk : ComputableInPolyTime k e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hy : ComputableInPolyTime y e encV) :
    ComputableInPolyTime (fun z => previous (o z) (k z) (a z) (b z) (j z) (y z)) e encRat :=
  ite_decide ((unary_add' hk (const 1)).decide_eq' hj)
    (rankCell_poly (pull_poly ho hk hy) ha hb) (const 0)

theorem bCell_poly (ho : ComputableInPolyTime o e encObj)
    (hk : ComputableInPolyTime k e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hy : ComputableInPolyTime y e encV) :
    ComputableInPolyTime (fun z => bCell (o z) (k z) (a z) (b z) (j z) (i z) (y z))
      e encRat :=
  rat_sub' (previous_poly ho hk ha hb hj hy)
    (ite_decide (hk.decide_eq' hj) (blockCell_poly ho ha hb hi hy) (const 0))

theorem vCell_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hk : ComputableInPolyTime k e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun z => vCell (o z) (t z) (k z) (a z) (b z)) e encRat :=
  previous_poly ho hk ha hb ht ho.snd'.snd'.snd'

end Poly

#print axioms testP_eq
#print axioms testB_eq
#print axioms testB_poly
#print axioms bCell_eq
#print axioms bCell_poly
end FPTASBoth.HardInput.Store.LP.Sep

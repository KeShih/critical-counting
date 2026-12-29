import FPTASBoth.LP.Extract
import FPTASBoth.LP.Row
import FPTASBoth.LA.Inverse
import Mathlib.Data.List.FinRange

/-! Finish extraction with a rational inverse program. The inverse is called
on the exact Gram table produced by Extract.gram. The key, time check and
certification fallback of each operator use the original entry index. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT)
open CritFPTAS.LOPerc
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.LOT.ObjMerge (merge)
namespace FPTASBoth.HardInput.Store.LP.Extract

def projection (o : Obj) (t : ℕ) (s : ℚ) (F : Point) (j : ℕ) : Mat :=
  LA.mul (wide o t) (LA.inverse (gram o t s F j)) (zmat o t s F j)

def opAt (o : Obj) (t : ℕ) (s : ℚ) (F : Point) (i : ℕ) : Mat :=
  let j := (ObjMerge.itemAt o i).1.1
  if j < t then LA.mul (wide o t) (ymat o t F j i) (projection o t s F j)
  else LA.zeroMat (wide o t) (wide o t)

def emit (o : Obj) (t : ℕ) (s : ℚ) (F : Point) (i : ℕ) : Entry :=
  checkedEntry (ObjMerge.itemAt o i).1 (opAt o t s F i)

def entries (o : Obj) (t : ℕ) (s : ℚ) (F : Point) : List Entry :=
  (List.range o.2.1.length).map (emit o t s F)

def product (o : Obj) (t : ℕ) (p : LPrm) (H : Point) : Comp :=
  let F := factors p H
  (wide o t,entries o t p.σ F,startVec o t,normalize p.τa (readout o t F))

section Spec

variable {n d : ℕ} (o : ObjRepT (Fin n) d) (t : ℕ) (s : ℚ) (F : Pt o t)

theorem projection_eq (j : Fin (t+1)) :
    projection (obj o) t s (point F) j.val =
      LA.mat (m := o.r) (n := wdt o t) (pmat o t s F j) := by
  rw [projection,wide_eq,gram_eq o t F s j,LA.inverse_eq,zmat_eq o t F s j]
  let G := CritFPTAS.KLA.invQ o.r (ghat o t s F j)
  let Z : Matrix (Fin o.r) (Fin (wdt o t)) ℚ := zvec o t s F j
  refine (LA.mul_eq G Z).trans ?_
  apply congrArg (LA.mat (m := o.r) (n := wdt o t))
  funext q a
  exact Matrix.mul_apply (M := G) (N := Z) (i := q) (k := a)

theorem opAt_eq (i : Fin o.ent.length) :
    opAt (obj o) t s (point F) i.val = LA.mat (mEnt o t s F i) := by
  have htime : (ObjMerge.itemAt (obj o) i.val).1.1 = (o.ent.get i).1.1 := by
    rw [ObjMerge.itemAt_eq] <;> rfl
  simp only [opAt,htime,wide_eq,mEnt]
  by_cases h : (o.ent.get i).1.1 < t
  · rw [if_pos h]
    erw [dif_pos h]
    let j : Fin t := ⟨(o.ent.get i).1.1,h⟩
    change LA.mul (wdt o t) (ymat (obj o) t (point F) j.val i.val)
      (projection (obj o) t s (point F) j.castSucc.val) = _
    rw [ymat_eq o t F j i,projection_eq o t s F j.castSucc]
    let Y : Matrix (Fin (wdt o t)) (Fin o.r) ℚ :=
      fun a q => yvec o t F j (finProdFinEquiv (i,q)) a
    let P : Matrix (Fin o.r) (Fin (wdt o t)) ℚ := pmat o t s F j.castSucc
    refine (LA.mul_eq Y P).trans ?_
    apply congrArg (LA.mat (m := wdt o t) (n := wdt o t))
    funext a b
    exact Matrix.mul_apply (M := Y) (N := P) (i := a) (k := b)
  · rw [if_neg h]
    erw [dif_neg h]
    exact LA.zeroMat_eq _ _

theorem emit_eq (i : Fin o.ent.length) :
    emit (obj o) t s (point F) i.val =
      entry (certEnt (o.ent.get i).1 (mEnt o t s F i)) := by
  rw [emit,ObjMerge.itemAt_eq,opAt_eq o t s F i]
  exact checkedEntry_eq (o.ent.get i).1 (mEnt o t s F i)

theorem entries_eq :
    entries (obj o) t s (point F) =
      ((List.finRange o.ent.length).map
        (fun i => certEnt (o.ent.get i).1 (mEnt o t s F i))).map entry := by
  rw [entries,Sep.count_eq,LA.range_eq,List.ofFn_eq_map,List.map_map]
  apply List.map_congr_left
  intro i _
  exact emit_eq o t s F i

theorem product_eq (p : LPrm) :
    product (obj o) t p (point F) = comp (outRepAt o t p F) := by
  let f : Pt o t := facs o t p F
  simp only [product,factors_eq o t p F]
  change (wide (obj o) t, entries (obj o) t p.σ (point f),startVec (obj o) t,
    normalize p.τa (readout (obj o) t (point f))) = _
  rw [wide_eq,entries_eq o t p.σ f,startVec_eq,readout_eq o t f,normalize_eq] <;> rfl

theorem product_val (p : LPrm) :
    product (obj o) t p (point F) =
      comp (outRepAtM o t p (fun j => vmat o j) (hsPt o t p.ε) F).val := by
  rw [(outRepAtM_val o t p F).2.2.2.2.2.2,product_eq o t F p]

end Spec

section Poly

variable {X : Type} {e : X ↪ List Bool} {o : X → Obj} {p : X → LPrm}
  {t i j : X → ℕ} {s : X → ℚ} {F : X → Point}

theorem projection_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hs : ComputableInPolyTime s e encRat)
    (hF : ComputableInPolyTime F e encPoint) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => projection (o x) (t x) (s x) (F x) (j x)) e encM :=
  LA.mul_poly (wide_poly ho ht) (LA.inverse_raw.comp (gram_poly ho ht hs hF hj))
    (zmat_poly ho ht hs hF hj)

theorem opAt_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hs : ComputableInPolyTime s e encRat)
    (hF : ComputableInPolyTime F e encPoint) (hk : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => opAt (o x) (t x) (s x) (F x) (i x)) e encM := by
  have hj := (ObjMerge.itemAt_poly ho hk).fst'.fst'
  have hw := wide_poly ho ht
  exact ite_decide (unary_lt' hj ht)
    (LA.mul_poly hw (ymat_poly ho ht hF hj hk) (projection_poly ho ht hs hF hj))
    (LA.zeroMat_poly hw hw)

theorem emit_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hs : ComputableInPolyTime s e encRat)
    (hF : ComputableInPolyTime F e encPoint) (hk : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => emit (o x) (t x) (s x) (F x) (i x)) e encEntry :=
  checkedEntry_poly (ObjMerge.itemAt_poly ho hk).fst' (opAt_poly ho ht hs hF hk)

theorem entries_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hs : ComputableInPolyTime s e encRat)
    (hF : ComputableInPolyTime F e encPoint) :
    ComputableInPolyTime (fun x => entries (o x) (t x) (s x) (F x)) e (encList encEntry) := by
  have hx := ComputableInPolyTime.fst e encUnary
  have hk := ComputableInPolyTime.snd e encUnary
  exact listTabulate (g := fun x => emit (o x) (t x) (s x) (F x))
    (length_list' ho.snd'.fst')
    (emit_poly (ho.comp hx) (ht.comp hx) (hs.comp hx) (hF.comp hx) hk)

theorem product_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hp : ComputableInPolyTime p e encPrm)
    (hH : ComputableInPolyTime F e encPoint) :
    ComputableInPolyTime (fun x => product (o x) (t x) (p x) (F x)) e encComp := by
  have hF := factors_poly hp hH
  have hl := entries_poly ho ht (prm_σ_poly.comp hp) hF
  have hu := startVec_poly ho ht
  have hv := normalize_poly (prm_τa_poly.comp hp) (readout_poly ho ht hF)
  exact (wide_poly ho ht).prod (hl.prod (hu.prod hv))

end Poly

theorem product_raw :
    ComputableInPolyTime
      (fun z : ((Obj × ℕ) × LPrm) × Point => product z.1.1.1 z.1.1.2 z.1.2 z.2)
      (encProd (encProd (encProd encObj encUnary) encPrm) encPoint) encComp := by
  have h := ComputableInPolyTime.fst (encProd (encProd encObj encUnary) encPrm) encPoint
  have H := ComputableInPolyTime.snd (encProd (encProd encObj encUnary) encPrm) encPoint
  exact product_poly h.fst'.fst' h.fst'.snd' h.snd' H

section Real

variable {X E : Type} {e : X ↪ List Bool} {r : E → X}
  {d : ℕ} {n t : E → ℕ} {o : ∀ z, ObjRepT (Fin (n z)) d}
  {p : E → LPrm} {H : ∀ z, Pt (o z) (t z)}

theorem product_realize (ho : Realize e r encObj (fun z => obj (o z)))
    (ht : Realize e r encUnary t) (hp : Realize e r encPrm p)
    (hH : Realize e r encPoint (fun z => point (H z))) :
    Realize e r encComp (fun z => comp (outRepAt (o z) (t z) (p z) (H z))) := by
  obtain ⟨u,hu,hu'⟩ := ho
  obtain ⟨v,hv,hv'⟩ := ht
  obtain ⟨w,hw,hw'⟩ := hp
  obtain ⟨a,ha,ha'⟩ := hH
  refine ⟨_,product_poly hu hv hw ha,fun z => ?_⟩
  change product (u (r z)) (v (r z)) (w (r z)) (a (r z)) = _
  rw [hu',hv',hw',ha',product_eq (o z) (t z) (H z) (p z)]

theorem linear_realize (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (b : Bool) : Realize encWork (work K b) encMix (fun z => mix (linear K b z)) := by
  have ht : Realize encWork (work K b) encUnary (fun z => z.2.val) :=
    ⟨_,(ComputableInPolyTime.fst encRow encObj).snd',fun _ => rfl⟩
  obtain ⟨f,hf,he⟩ := product_realize (r := work K b) (e := encWork)
    (n := fun z => (visit K z).x.n) (t := fun z => z.2.val)
    (o := fun z => merge (contact K b z)) (p := rowPrm K b)
    (H := fun z => hfPt (merge (contact K b z)) z.2.val (rowPrm K b z))
    (ObjMerge.row_realize K b) ht (prm_realize K hk b) (row_certified K hk b)
  have hone : ComputableInPolyTime (fun _ => (1 : ℚ)) encWork encRat :=
    ComputableInPolyTime.const 1
  refine ⟨_,ComputableInPolyTime.replicate (const 1) (hone.prod hf),fun z => ?_⟩
  change [(1,f (work K b z))] = _
  rw [he z]
  exact one_product _

theorem linear_run (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (b : Bool) (ce : Row K → ℕ) :
    Run (α := fun z => CritFPTAS.MixRepT (Fin (visit K z).x.n) d)
      encWork (work K b) encMix (fun _ => mix)
      (fun z => lmoPercM (ce z) (Fin (visit K z).x.n) (contact K b z) z.2.val (rowEta K z)) := by
  apply Run.of_value
  obtain ⟨f,hf,he⟩ := linear_realize K hk b
  refine ⟨f,hf,fun z => ?_⟩
  change f (work K b z) =
    mix (lmoPercM (ce z) (Fin (visit K z).x.n) (contact K b z) z.2.val (rowEta K z)).val
  rw [lmoPercM_val]
  exact he z

end Real

#print axioms projection_eq
#print axioms opAt_eq
#print axioms entries_eq
#print axioms product_eq
#print axioms product_val
#print axioms product_poly
#print axioms product_realize
#print axioms product_raw
#print axioms linear_realize
#print axioms linear_run

end FPTASBoth.HardInput.Store.LP.Extract

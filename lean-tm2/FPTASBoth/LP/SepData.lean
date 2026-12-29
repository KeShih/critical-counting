import FPTASBoth.HardMergeRead
import FPTASBoth.LA.Mirror
import CritFPTAS.LOPercDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! The rational Gram program on ordinary lists. All lengths and indices
are unary. A block of width r begins at r*i. The two products in sandwich
are associated in the same order as the sums of congrV. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT)
open CritFPTAS.LOPerc (Pt nH vmat congrV gq smat blk vtq symQ valq indV)
namespace FPTASBoth.HardInput.Store.LP.Sep
open ObjMerge (coreAt coreAt_eq coreAt_poly read_matrix)

def width (o : Obj) : ℕ := o.2.1.length * o.1

def layer (x : List Mat) (j : ℕ) := x.getD j []

def stack (o : Obj) (j : ℕ) : Mat :=
  LA.tabMat o.1 (width o) fun p a => LA.readM (coreAt o j (a / o.1)) p (a % o.1)

def sandwich (o : Obj) (j : ℕ) (H : Mat) : Mat :=
  LA.mul o.1 (stack o j) (LA.mul o.1 H (LA.transpose (width o) (stack o j)))

def gram (o : Obj) (x : List Mat) (j : ℕ) : Mat :=
  if j = 0 then LA.outer o.2.2.1 o.2.2.1
  else sandwich o (j-1) (layer x (j-1))

def slack (o : Obj) (ε : ℚ) (x : List Mat) (j i : ℕ) : Mat :=
  LA.tabMat o.1 o.1 fun q r =>
    LA.readM (gram o x j) q r + (if q = r then ε else 0)
      - LA.readM (layer x j) (q + o.1 * i) (r + o.1 * i)

def pull (o : Obj) (j : ℕ) (y : Vec) : Vec :=
  LA.mulVec (LA.transpose (width o) (stack o j)) y

def sym (s : Mat) : Mat :=
  LA.tabLike s fun a b => (LA.readM s a b + LA.readM s b a) / 2

def value (o : Obj) (t : ℕ) (x : List Mat) : ℚ :=
  LA.dot o.2.2.2 (LA.mulVec (gram o x t) o.2.2.2)

def violated (o : Obj) (t : ℕ) (θ : ℚ) (x : List Mat) : ℚ :=
  if value o t x < θ then 1 else 0

section Spec
variable {n d : ℕ} (o : ObjRepT (Fin n) d) (t : ℕ) (x : Pt o t)

theorem width_eq : width (obj o) = nH o := by
  simp only [width,obj,List.length_map,nH]

theorem count_eq : (obj o).2.1.length = o.ent.length := by
  simp only [obj,List.length_map]

theorem layer_eq (j : Fin t) :
    layer (List.ofFn fun k => matrix (x k)) j.val = LA.mat (x j) := by
  rw [layer,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),
    List.getElem_ofFn] <;> rfl

theorem stack_eq (j : ℕ) : stack (obj o) j = LA.mat (vmat o j) := by
  rw [stack,width_eq]
  change LA.tabMat o.r (nH o) _ = _
  rw [LA.tabMat_eq]
  apply congrArg (LA.mat (m := o.r) (n := nH o))
  funext p a
  change LA.readM (coreAt (obj o) j a.divNat.val) p.val a.modNat.val = _
  rw [coreAt_eq,read_matrix] <;> rfl

theorem sandwich_eq (j : ℕ) (H : Matrix (Fin (nH o)) (Fin (nH o)) ℚ) :
    sandwich (obj o) j (LA.mat H) = LA.mat (congrV o j H) := by
  rw [sandwich,width_eq,stack_eq,LA.transpose_eq]
  change LA.mul o.r _ (LA.mul o.r _ _) = _
  rw [LA.mul_eq,LA.mul_eq]
  apply congrArg (LA.mat (m := o.r) (n := o.r))
  funext p q
  simp only [Matrix.mul_apply,Matrix.transpose_apply,congrV]

theorem gram_eq (j : ℕ) (hj : j ≤ t) :
    gram (obj o) (List.ofFn fun k => matrix (x k)) j = LA.mat (gq o t x j) := by
  cases j with
  | zero =>
    rw [gram,if_pos rfl]
    exact LA.outer_eq o.f o.f
  | succ j =>
    have h : j < t := hj
    rw [gram,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,gq,dif_pos h]
    have he : layer (List.ofFn fun k => matrix (x k)) j = LA.mat (x ⟨j,h⟩) :=
      layer_eq o t x ⟨j,h⟩
    rw [he,sandwich_eq]

theorem slack_eq (ε : ℚ) (j : Fin t) (i : Fin o.ent.length) :
    slack (obj o) ε (List.ofFn fun k => matrix (x k)) j.val i.val =
      LA.mat (smat o t ε x j i) := by
  rw [slack,gram_eq o t x _ j.isLt.le,layer_eq o t x j]
  change LA.tabMat o.r o.r _ = _
  rw [LA.tabMat_eq]
  apply congrArg (LA.mat (m := o.r) (n := o.r))
  funext q r
  change LA.readM (LA.mat (gq o t x j.val)) q.val r.val + (if q.val = r.val then ε else 0)
    - LA.readM (LA.mat (x j)) (finProdFinEquiv (i,q)).val (finProdFinEquiv (i,r)).val = _
  rw [LA.readM_eq,LA.readM_eq] <;> rfl

theorem pull_eq (j : ℕ) (y : Fin o.r → ℚ) :
    pull (obj o) j (LA.vec y) = LA.vec (vtq o j y) := by
  rw [pull,width_eq,stack_eq,LA.transpose_eq,LA.mulVec_eq] <;> rfl

theorem sym_eq {r : ℕ} (S : Matrix (Fin r) (Fin r) ℚ) :
    sym (LA.mat S) = LA.mat (symQ S) := by
  simp only [sym,LA.tabLike_eq,LA.readM_eq]
  rfl

theorem value_eq :
    value (obj o) t (List.ofFn fun k => matrix (x k)) = valq o t x := by
  rw [value,gram_eq o t x t le_rfl]
  change LA.dot (LA.vec o.e) (LA.mulVec _ (LA.vec o.e)) = _
  rw [LA.mulVec_eq,LA.dot_eq] <;> rfl

theorem violated_eq (θ : ℚ) :
    violated (obj o) t θ (List.ofFn fun k => matrix (x k)) = indV o t θ x := by
  rw [violated,value_eq o t x] <;> rfl

end Spec

section Poly
variable {X : Type} {e : X ↪ List Bool} {o : X → Obj} {x : X → List Mat} {s : X → Mat}
    {i j t : X → ℕ} {ε θ : X → ℚ} {y : X → Vec}

theorem width_poly (ho : ComputableInPolyTime o e encObj) :
    ComputableInPolyTime (fun z => width (o z)) e encUnary :=
  unary_mul' (length_list' ho.snd'.fst') ho.fst'

theorem layer_poly (hx : ComputableInPolyTime x e (encList encM))
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun z => layer (x z) (j z)) e encM :=
  listGetDWithInput hx hj []

theorem stack_poly (ho : ComputableInPolyTime o e encObj)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun z => stack (o z) (j z)) e encM := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have ha := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hr := ho.fst'.comp hz.fst'
  exact LA.tabMat_poly (f := fun z p a =>
    LA.readM (coreAt (o z) (j z) (a / (o z).1)) p (a % (o z).1)) ho.fst' (width_poly ho)
    (LA.readM_poly (coreAt_poly (ho.comp hz.fst') (hj.comp hz.fst') (unary_div' ha hr))
      hz.snd' (unary_mod' ha hr))

theorem sandwich_poly (ho : ComputableInPolyTime o e encObj)
    (hj : ComputableInPolyTime j e encUnary) (hs : ComputableInPolyTime s e encM) :
    ComputableInPolyTime (fun z => sandwich (o z) (j z) (s z)) e encM := by
  have hv := stack_poly ho hj
  exact LA.mul_poly ho.fst' hv
    (LA.mul_poly ho.fst' hs (LA.transpose_poly (width_poly ho) hv))

theorem gram_poly (ho : ComputableInPolyTime o e encObj)
    (hx : ComputableInPolyTime x e (encList encM)) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun z => gram (o z) (x z) (j z)) e encM := by
  have hk := unary_sub' hj (const 1)
  exact ite_decide (hj.decide_eq' (const 0))
    (LA.outer_poly ho.snd'.snd'.fst' ho.snd'.snd'.fst')
    (sandwich_poly ho hk (layer_poly hx hk))

theorem slack_poly (ho : ComputableInPolyTime o e encObj)
    (hε : ComputableInPolyTime ε e encRat) (hx : ComputableInPolyTime x e (encList encM))
    (hj : ComputableInPolyTime j e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => slack (o z) (ε z) (x z) (j z) (i z)) e encM := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hr := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hoff := (unary_mul' ho.fst' hi).comp hz.fst'
  exact LA.tabMat_poly (f := fun z q r =>
    LA.readM (gram (o z) (x z) (j z)) q r + (if q = r then ε z else 0) -
      LA.readM (layer (x z) (j z)) (q + (o z).1 * i z) (r + (o z).1 * i z))
    ho.fst' ho.fst'
    (rat_sub' (rat_add' (LA.readM_poly ((gram_poly ho hx hj).comp hz.fst') hz.snd' hr)
      (ite_decide (hz.snd'.decide_eq' hr) (hε.comp hz.fst') (const 0)))
      (LA.readM_poly ((layer_poly hx hj).comp hz.fst') (unary_add' hz.snd' hoff)
        (unary_add' hr hoff)))

theorem pull_poly (ho : ComputableInPolyTime o e encObj)
    (hj : ComputableInPolyTime j e encUnary) (hy : ComputableInPolyTime y e encV) :
    ComputableInPolyTime (fun z => pull (o z) (j z) (y z)) e encV :=
  LA.mulVec_poly (LA.transpose_poly (width_poly ho) (stack_poly ho hj)) hy

theorem sym_poly (hs : ComputableInPolyTime s e encM) :
    ComputableInPolyTime (fun z => sym (s z)) e encM := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hb := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have h := hs.comp hz.fst'
  exact LA.tabLike_poly (f := fun z a b =>
    (LA.readM (s z) a b + LA.readM (s z) b a) / 2) hs
    (rat_div' (rat_add' (LA.readM_poly h hz.snd' hb) (LA.readM_poly h hb hz.snd')) (const 2))

theorem value_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hx : ComputableInPolyTime x e (encList encM)) :
    ComputableInPolyTime (fun z => value (o z) (t z) (x z)) e encRat :=
  LA.dot_poly ho.snd'.snd'.snd'
    (LA.mulVec_poly (gram_poly ho hx ht) ho.snd'.snd'.snd')

theorem violated_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hθ : ComputableInPolyTime θ e encRat)
    (hx : ComputableInPolyTime x e (encList encM)) :
    ComputableInPolyTime (fun z => violated (o z) (t z) (θ z) (x z)) e encRat :=
  ite_decide (rat_lt' (value_poly ho ht hx) hθ) (const 1) (const 0)
end Poly

#print axioms stack_eq
#print axioms gram_eq
#print axioms slack_eq
#print axioms value_eq
#print axioms slack_poly
#print axioms violated_poly
end FPTASBoth.HardInput.Store.LP.Sep

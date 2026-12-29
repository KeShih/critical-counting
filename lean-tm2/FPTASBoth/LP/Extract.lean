import FPTASBoth.LP.Move
import FPTASBoth.LP.Params
import FPTASBoth.LP.SepData
import FPTASBoth.LA.LDLPerc

/-! Rational data for extraction. The block number is the quotient by the
block size. The remainder addresses the image, noise and start coordinates.
The column counts below are explicit even when there are no rows. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT)
open CritFPTAS.LOPerc
open CritFPTAS.KLA (sqrtHi)
namespace FPTASBoth.HardInput.Store.LP.Extract

def mixed (p : LPrm) (H : Mat) : Mat :=
  LA.add (LA.scale (1 - p.lam) H)
    (LA.scale p.lam (LA.scale (p.ε / 2) (LA.ident H.length)))

def factors (p : LPrm) (x : Point) : Point :=
  x.map fun H => LA.LDL.factor p.τ (mixed p H)

def block (o : Obj) : ℕ := Sep.width o + (o.1 + 1)
def wide (o : Obj) (t : ℕ) : ℕ := (t + 1) * block o

def aggregate (o : Obj) (F : Point) (j : ℕ) : Mat :=
  if j = 0 then LA.zeroMat (Sep.width o) o.1
  else LA.mul o.1 (Sep.layer F (j-1)) (LA.transpose (Sep.width o) (Sep.stack o (j-1)))

def zslot (o : Obj) (s : ℚ) (F : Point) (j q u : ℕ) : ℚ :=
  if u < Sep.width o then LA.readM (aggregate o F j) u q
  else if u - Sep.width o = q then s
  else if u - Sep.width o = o.1 then
    if j = 0 then LA.readV o.2.2.1 q else 0
  else 0

def zcell (o : Obj) (s : ℚ) (F : Point) (j q a : ℕ) : ℚ :=
  if a / block o = j then zslot o s F j q (a % block o) else 0

def zmat (o : Obj) (t : ℕ) (s : ℚ) (F : Point) (j : ℕ) : Mat :=
  LA.tabMat o.1 (wide o t) (zcell o s F j)

def yslot (o : Obj) (F : Point) (j a u : ℕ) : ℚ :=
  if u < Sep.width o then LA.readM (Sep.layer F j) u a else 0

def ycell (o : Obj) (F : Point) (j a v : ℕ) : ℚ :=
  if v / block o = j + 1 then yslot o F j a (v % block o) else 0

/-- A column for each inner index of entry i, embedded into block j+1. -/
def ymat (o : Obj) (t : ℕ) (F : Point) (j i : ℕ) : Mat :=
  LA.tabMat (wide o t) o.1 fun v q => ycell o F j (q + o.1 * i) v

def startVec (o : Obj) (t : ℕ) : Vec := LA.unitVec (wide o t) (Sep.width o + o.1)

def gram (o : Obj) (t : ℕ) (s : ℚ) (F : Point) (j : ℕ) : Mat :=
  let Z := zmat o t s F j
  LA.mul o.1 Z (LA.transpose (wide o t) Z)

def grams (o : Obj) (t : ℕ) (s : ℚ) (F : Point) : List Mat :=
  (List.range (t + 1)).map (gram o t s F)

def readout (o : Obj) (t : ℕ) (F : Point) : Vec :=
  LA.tab (wide o t) fun a => LA.dot o.2.2.2 (LA.col (zmat o t 0 F t) a)

def normalize (τ : ℚ) (w : Vec) : Vec :=
  LA.tab w.length fun a => LA.readV w a / sqrtHi (LA.dot w w) τ

section Spec

variable {n d : ℕ} (o : ObjRepT (Fin n) d) (t : ℕ) (p : LPrm) (F : Pt o t)

theorem mixed_eq (j : Fin t) :
    mixed p (LA.mat (F j)) = LA.mat (hoPt o t p F j) := by
  rw [mixed,LA.length_mat,LA.ident_eq,LA.scale_eq,LA.scale_eq,LA.scale_eq,LA.add_eq]
  apply congrArg (LA.mat (m := nH o) (n := nH o))
  funext a b
  by_cases h : a = b <;>
    simp [hoPt,hsPt,Matrix.one_apply,Fin.val_inj,h]

theorem factors_eq :
    factors p (point F) = point (o := o) (t := t) (facs o t p F) := by
  simp only [factors,point,map_array,mixed_eq o t p F,LA.LDL.factor_eq,facs]

theorem block_eq : block (obj o) = bsz o := by
  rw [block,Sep.width_eq] <;> rfl

theorem wide_eq : wide (obj o) t = wdt o t := by
  rw [wide,block_eq] <;> rfl

theorem layer_eq (j : Fin t) :
    Sep.layer (point F) j.val = LA.mat (F j) :=
  Sep.layer_eq o t F j

theorem aggregate_eq (j : Fin (t+1)) :
    aggregate (obj o) (point F) j.val = LA.mat (m := nH o) (n := o.r) (zcoord o t F j) := by
  cases j using Fin.cases with
  | zero =>
    change aggregate (obj o) (point F) 0 = _
    rw [aggregate,if_pos rfl,Sep.width_eq]
    change LA.zeroMat (nH o) o.r = _
    rw [LA.zeroMat_eq]
    apply congrArg (LA.mat (m := nH o) (n := o.r))
    funext k q
    simp only [Matrix.zero_apply,zcoord,Fin.cases_zero]
  | succ i =>
    rw [aggregate,Fin.val_succ,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,
      layer_eq,Sep.width_eq,Sep.stack_eq,LA.transpose_eq]
    change LA.mul o.r _ _ = _
    rw [LA.mul_eq]
    apply congrArg (LA.mat (m := nH o) (n := o.r))
    funext k q
    simp only [Matrix.mul_apply,Matrix.transpose_apply,zcoord,Fin.cases_succ]

theorem zslot_eq (s : ℚ) (j : Fin (t+1)) (q : Fin o.r) (u : Fin (bsz o)) :
    zslot (obj o) s (point F) j.val q.val u.val =
      match finSumFinEquiv.symm u with
      | .inl k => zcoord o t F j k q
      | .inr b => if b.val = q.val then s else
          if b.val = o.r then (if j.val = 0 then o.f q else 0) else 0 := by
  obtain ⟨c,rfl⟩ := (finSumFinEquiv (m := nH o) (n := o.r + 1)).surjective u
  rw [Equiv.symm_apply_apply]
  cases c with
  | inl k =>
    change zslot (obj o) s (point F) j.val q.val k.val = zcoord o t F j k q
    rw [zslot,Sep.width_eq,if_pos k.isLt,aggregate_eq,
      LA.readM_eq (m := nH o) (n := o.r) (zcoord o t F j) k q]
  | inr b =>
    change zslot (obj o) s (point F) j.val q.val (nH o + b.val) =
      if b.val = q.val then s else if b.val = o.r then (if j.val = 0 then o.f q else 0) else 0
    have hv : LA.readV (obj o).2.2.1 q.val = o.f q := LA.readV_eq o.f q
    rw [zslot,Sep.width_eq,if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left,hv] <;> rfl

theorem zcell_eq (s : ℚ) (j : Fin (t+1)) (q : Fin o.r) (a : Fin (wdt o t)) :
    zcell (obj o) s (point F) j.val q.val a.val = zvec o t s F j q a := by
  rw [zcell,block_eq]
  change (if a.divNat.val = j.val then zslot (obj o) s (point F) j.val q.val a.modNat.val
    else 0) = _
  have hp : (finProdFinEquiv (m := t+1) (n := bsz o)).symm a = (a.divNat,a.modNat) := rfl
  simp only [Fin.val_inj,zslot_eq,zvec,hp] <;>
    cases (finSumFinEquiv (m := nH o) (n := o.r+1)).symm a.modNat <;> rfl

theorem zmat_eq (s : ℚ) (j : Fin (t+1)) :
    zmat (obj o) t s (point F) j.val =
      LA.mat (m := o.r) (n := wdt o t) (zvec o t s F j) := by
  rw [zmat,wide_eq]
  change LA.tabMat o.r (wdt o t) _ = _
  rw [LA.tabMat_eq]
  apply congrArg (LA.mat (m := o.r) (n := wdt o t))
  funext q a
  exact zcell_eq o t F s j q a

theorem yslot_eq (j : Fin t) (a : Fin (nH o)) (u : Fin (bsz o)) :
    yslot (obj o) (point F) j.val a.val u.val =
      match finSumFinEquiv.symm u with
      | .inl k => F j k a
      | .inr _ => 0 := by
  obtain ⟨c,rfl⟩ := (finSumFinEquiv (m := nH o) (n := o.r + 1)).surjective u
  rw [Equiv.symm_apply_apply]
  cases c with
  | inl k =>
    change yslot (obj o) (point F) j.val a.val k.val = F j k a
    rw [yslot,Sep.width_eq,if_pos k.isLt,layer_eq,LA.readM_eq]
  | inr b =>
    change yslot (obj o) (point F) j.val a.val (nH o + b.val) = 0
    rw [yslot,Sep.width_eq,if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _))]

theorem ycell_eq (j : Fin t) (a : Fin (nH o)) (v : Fin (wdt o t)) :
    ycell (obj o) (point F) j.val a.val v.val = yvec o t F j a v := by
  rw [ycell,block_eq]
  change (if v.divNat.val = j.val + 1 then yslot (obj o) (point F) j.val a.val v.modNat.val
    else 0) = _
  have hp : (finProdFinEquiv (m := t+1) (n := bsz o)).symm v = (v.divNat,v.modNat) := rfl
  simp only [yslot_eq,yvec,hp] <;>
    cases (finSumFinEquiv (m := nH o) (n := o.r+1)).symm v.modNat <;> rfl

theorem ymat_eq (j : Fin t) (i : Fin o.ent.length) :
    ymat (obj o) t (point F) j.val i.val =
      LA.mat (m := wdt o t) (n := o.r)
        (fun a q => yvec o t F j (finProdFinEquiv (i,q)) a) := by
  rw [ymat,wide_eq]
  change LA.tabMat (wdt o t) o.r _ = _
  rw [LA.tabMat_eq]
  apply congrArg (LA.mat (m := wdt o t) (n := o.r))
  funext a q
  exact ycell_eq o t F j (finProdFinEquiv (i,q)) a

theorem startVec_eq : startVec (obj o) t = LA.vec (uvec o t) := by
  have h : (uIdx o t).val = nH o + o.r := by
    change nH o + o.r + bsz o * 0 = _
    simp
  rw [startVec,wide_eq,Sep.width_eq]
  change LA.unitVec (wdt o t) (nH o + o.r) = _
  rw [← h,LA.unitVec_eq] <;> rfl

theorem gram_eq (s : ℚ) (j : Fin (t+1)) :
    gram (obj o) t s (point F) j.val = LA.mat (ghat o t s F j) := by
  let Z : Matrix (Fin o.r) (Fin (wdt o t)) ℚ := zvec o t s F j
  rw [gram,zmat_eq o t F s j,wide_eq]
  change LA.mul o.r (LA.mat Z) (LA.transpose (wdt o t) (LA.mat Z)) = _
  rw [LA.transpose_eq Z, LA.mul_eq Z _]
  apply congrArg (LA.mat (m := o.r) (n := o.r))
  funext q q'
  exact Matrix.mul_apply (M := Z) (N := Z.transpose) (i := q) (k := q')

theorem grams_eq (s : ℚ) :
    grams (obj o) t s (point F) = List.ofFn fun j => LA.mat (ghat o t s F j) := by
  simp only [grams,LA.range_eq,gram_eq o t F s]

theorem readout_eq : readout (obj o) t (point F) = LA.vec (wvec o t F) := by
  rw [readout,wide_eq,LA.tab_eq]
  apply congrArg (LA.vec (n := wdt o t))
  funext a
  change LA.dot (LA.vec o.e) (LA.col (zmat (obj o) t 0 (point F) (Fin.last t).val) a.val) = _
  rw [zmat_eq o t F 0 (Fin.last t),
      LA.col_eq (m := o.r) (n := wdt o t) (zvec o t 0 F (Fin.last t)) a,LA.dot_eq] <;> rfl

theorem normalize_eq {m : ℕ} (τ : ℚ) (w : Fin m → ℚ) :
    normalize τ (LA.vec w) = LA.vec (fun a => w a / sqrtHi (∑ i, w i * w i) τ) := by
  simp only [normalize,LA.length_vec,LA.tab_eq,LA.dot_eq,LA.readV_eq]

end Spec

section Poly
variable {X : Type} {e : X ↪ List Bool} {o : X → Obj} {p : X → LPrm}
  {F : X → Point} {t i j a q u : X → ℕ} {s : X → ℚ}

theorem mixed_poly {H : X → Mat} (hp : ComputableInPolyTime p e encPrm)
    (hH : ComputableInPolyTime H e encM) :
    ComputableInPolyTime (fun x => mixed (p x) (H x)) e encM := by
  have hl := prm_lam_poly.comp hp
  have he := rat_div' (prm_ε_poly.comp hp) (const 2)
  exact LA.add_poly (LA.scale_poly (rat_sub' (const 1) hl) hH)
    (LA.scale_poly hl (LA.scale_poly he (LA.ident_poly (length_list' hH))))

theorem factors_poly (hp : ComputableInPolyTime p e encPrm)
    (hx : ComputableInPolyTime F e encPoint) :
    ComputableInPolyTime (fun x => factors (p x) (F x)) e encPoint := by
  have hr := ComputableInPolyTime.fst encPrm encM
  have hA := ComputableInPolyTime.snd encPrm encM
  exact mapWith (LA.LDL.factor_poly (prm_τ_poly.comp hr) (mixed_poly hr hA)) hp hx

theorem block_poly (ho : ComputableInPolyTime o e encObj) :
    ComputableInPolyTime (fun x => block (o x)) e encUnary :=
  unary_add' (Sep.width_poly ho) (unary_add' ho.fst' (const 1))

theorem wide_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => wide (o x) (t x)) e encUnary :=
  unary_mul' (unary_add' ht (const 1)) (block_poly ho)

theorem aggregate_poly (ho : ComputableInPolyTime o e encObj)
    (hF : ComputableInPolyTime F e encPoint) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => aggregate (o x) (F x) (j x)) e encM := by
  have hn := Sep.width_poly ho
  have hk := unary_sub' hj (const 1)
  exact ite_decide (hj.decide_eq' (const 0)) (LA.zeroMat_poly hn ho.fst')
    (LA.mul_poly ho.fst' (Sep.layer_poly hF hk) (LA.transpose_poly hn (Sep.stack_poly ho hk)))

theorem zslot_poly (ho : ComputableInPolyTime o e encObj)
    (hs : ComputableInPolyTime s e encRat) (hF : ComputableInPolyTime F e encPoint)
    (hj : ComputableInPolyTime j e encUnary) (hq : ComputableInPolyTime q e encUnary)
    (hu : ComputableInPolyTime u e encUnary) :
    ComputableInPolyTime (fun x => zslot (o x) (s x) (F x) (j x) (q x) (u x)) e encRat := by
  have hn := Sep.width_poly ho
  have hb := unary_sub' hu hn
  have hf := LA.readV_poly ho.snd'.snd'.fst' hq
  exact ite_decide (unary_lt' hu hn) (LA.readM_poly (aggregate_poly ho hF hj) hu hq)
    (ite_decide (hb.decide_eq' hq) hs (ite_decide (hb.decide_eq' ho.fst')
      (ite_decide (hj.decide_eq' (const 0)) hf (const 0)) (const 0)))

theorem zcell_poly (ho : ComputableInPolyTime o e encObj)
    (hs : ComputableInPolyTime s e encRat) (hF : ComputableInPolyTime F e encPoint)
    (hj : ComputableInPolyTime j e encUnary) (hq : ComputableInPolyTime q e encUnary)
    (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => zcell (o x) (s x) (F x) (j x) (q x) (a x)) e encRat := by
  have hb := block_poly ho
  exact ite_decide ((unary_div' ha hb).decide_eq' hj)
    (zslot_poly ho hs hF hj hq (unary_mod' ha hb)) (const 0)

theorem zmat_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hs : ComputableInPolyTime s e encRat)
    (hF : ComputableInPolyTime F e encPoint) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => zmat (o x) (t x) (s x) (F x) (j x)) e encM := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have ha := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  exact LA.tabMat_poly (f := fun x => zcell (o x) (s x) (F x) (j x))
    ho.fst' (wide_poly ho ht)
    (zcell_poly (ho.comp hz.fst') (hs.comp hz.fst') (hF.comp hz.fst') (hj.comp hz.fst')
      hz.snd' ha)

theorem yslot_poly (ho : ComputableInPolyTime o e encObj)
    (hF : ComputableInPolyTime F e encPoint) (hj : ComputableInPolyTime j e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hu : ComputableInPolyTime u e encUnary) :
    ComputableInPolyTime (fun x => yslot (o x) (F x) (j x) (a x) (u x)) e encRat :=
  ite_decide (unary_lt' hu (Sep.width_poly ho))
    (LA.readM_poly (Sep.layer_poly hF hj) hu ha) (const 0)

theorem ycell_poly (ho : ComputableInPolyTime o e encObj)
    (hF : ComputableInPolyTime F e encPoint) (hj : ComputableInPolyTime j e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hu : ComputableInPolyTime u e encUnary) :
    ComputableInPolyTime (fun x => ycell (o x) (F x) (j x) (a x) (u x)) e encRat := by
  have hb := block_poly ho
  exact ite_decide ((unary_div' hu hb).decide_eq' (unary_add' hj (const 1)))
    (yslot_poly ho hF hj ha (unary_mod' hu hb)) (const 0)

theorem ymat_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hF : ComputableInPolyTime F e encPoint)
    (hj : ComputableInPolyTime j e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => ymat (o x) (t x) (F x) (j x) (i x)) e encM := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hq := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have ha := unary_add' hq ((unary_mul' ho.fst' hi).comp hz.fst')
  exact LA.tabMat_poly (f := fun x v q => ycell (o x) (F x) (j x) (q + (o x).1 * i x) v)
    (wide_poly ho ht) ho.fst'
    (ycell_poly (ho.comp hz.fst') (hF.comp hz.fst') (hj.comp hz.fst') ha hz.snd')

theorem startVec_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => startVec (o x) (t x)) e encV :=
  LA.unitVec_poly (wide_poly ho ht) (unary_add' (Sep.width_poly ho) ho.fst')

theorem gram_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hs : ComputableInPolyTime s e encRat)
    (hF : ComputableInPolyTime F e encPoint) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => gram (o x) (t x) (s x) (F x) (j x)) e encM := by
  have hz := zmat_poly ho ht hs hF hj
  exact LA.mul_poly ho.fst' hz (LA.transpose_poly (wide_poly ho ht) hz)

theorem grams_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hs : ComputableInPolyTime s e encRat)
    (hF : ComputableInPolyTime F e encPoint) :
    ComputableInPolyTime (fun x => grams (o x) (t x) (s x) (F x)) e (encList encM) := by
  have hx := ComputableInPolyTime.fst e encUnary
  have hj := ComputableInPolyTime.snd e encUnary
  exact listTabulate (g := fun x => gram (o x) (t x) (s x) (F x))
    (unary_add' ht (const 1)) (gram_poly (ho.comp hx) (ht.comp hx)
      (hs.comp hx) (hF.comp hx) hj)

theorem readout_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hF : ComputableInPolyTime F e encPoint) :
    ComputableInPolyTime (fun x => readout (o x) (t x) (F x)) e encV := by
  have hx := ComputableInPolyTime.fst e encUnary
  have ha := ComputableInPolyTime.snd e encUnary
  have hz := zmat_poly ho ht (const 0) hF ht
  exact LA.tab_poly (f := fun x a => LA.dot (o x).2.2.2 (LA.col (zmat (o x) (t x) 0 (F x)
      (t x)) a)) (wide_poly ho ht)
    (LA.dot_poly (ho.snd'.snd'.snd'.comp hx) (LA.col_poly (hz.comp hx) ha))

theorem normalize_poly {w : X → Vec} (hs : ComputableInPolyTime s e encRat)
    (hw : ComputableInPolyTime w e encV) :
    ComputableInPolyTime (fun x => normalize (s x) (w x)) e encV := by
  have hx := ComputableInPolyTime.fst e encUnary
  have ha := ComputableInPolyTime.snd e encUnary
  have hn := sqrtHi_poly (LA.dot_poly hw hw) hs
  exact LA.tab_poly (f := fun x a => LA.readV (w x) a / sqrtHi (LA.dot (w x) (w x)) (s x))
    (length_list' hw) (rat_div' (LA.readV_poly (hw.comp hx) ha) (hn.comp hx))

end Poly

#print axioms factors_eq
#print axioms factors_poly
#print axioms wide_poly
#print axioms zmat_eq
#print axioms zmat_poly
#print axioms ymat_eq
#print axioms ymat_poly
#print axioms grams_eq
#print axioms grams_poly
#print axioms startVec_eq
#print axioms startVec_poly
#print axioms readout_eq
#print axioms readout_poly
#print axioms normalize_eq
#print axioms normalize_poly

end FPTASBoth.HardInput.Store.LP.Extract

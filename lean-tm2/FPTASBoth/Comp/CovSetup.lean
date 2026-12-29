import FPTASBoth.Comp.CovEval
import FPTASBoth.Comp.MixRow
import FPTASBoth.Comp.SelCore
import FPTASBoth.HardKronBasic

/-! Materialize the matrices and endpoints for the doubled product. The first
factor uses the suffix of the reports. The second factor reads the prefix
only on the layers strictly before s. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT TKey MixRepT)
open CritFPTAS.CompC (CutQ RProd mixQ projAtQ projMat keyDrop keyTake kronV kronUnit)

namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.Cov

abbrev encCuts := encList encCut

def projection (r : ℕ) (cs : List Cut) (j : ℕ) : Mat :=
  if j = 0 then LA.ident r
  else LA.sub (LA.ident r) (cs.getD (j-1) (LA.ident r,[])).1

def projected (m : Mix) (cs : List Cut) (q : Keys.Key) : Mat :=
  LA.mul (width m) (core m q) (projection (width m) cs q.1)

def doubled (m : Mix) (cs : List Cut) (k s : ℕ) (q : Keys.Key) : Mat :=
  Kron.mprod (width m) (width m) (projected m cs (Kron.rightKey k q))
    (if q.1 < s then projected m cs (Kron.leftKey k q) else LA.ident (width m))

def unit (r a b : ℕ) : Vec := LA.unitVec (r*r) (Index.prodRank r (a,b))

def matrices (m : Mix) (cs : List Cut) (k s : ℕ) (o : Obj) : List Mat :=
  o.2.1.map fun a => doubled m cs k s a.1

def prepare (m : Mix) (u : Vec) (cs : List Cut) (k s : ℕ) (o : Obj) : Eval.Args :=
  (o,matrices m cs k s o,Kron.vprod (width m) (width m) u u,s)

def contract (r : ℕ) (o : Obj) (X : Mat) : Mat :=
  LA.tabMat r r fun a b => Eval.finish o.2.2.2 X (unit r a b)

section Spec
variable {n d r : ℕ}

theorem projection_eq (cs : List (CutQ r)) (j : ℕ) :
    projection r (cs.map cut) j = LA.mat (projAtQ cs j) := by
  have h : (cs.map cut).getD (j-1) (LA.ident r,[]) = cut (cs.getD (j-1) (CutQ.none r)) := by
    rw [LA.ident_eq]
    exact List.getD_map (n := j-1) cs (CutQ.none r) cut
  rw [projection,projAtQ]
  split
  · exact LA.ident_eq r
  · rw [h,LA.ident_eq]
    exact LA.sub_eq _ _

theorem projected_eq (m : MixRepT (Fin n) d) (τ : ℚ)
    (cs : List (CutQ (mixQ m τ).r)) (q : TKey (Fin n) d) :
    projected (mix m) (cs.map cut) (Keys.packKey q) = LA.mat (projMat (mixQ m τ) cs q) := by
  rw [projected,width_mixQ m τ,core_eq m τ,projection_eq,LA.mul_eq] <;> rfl

theorem doubled_eq (m : MixRepT (Fin n) d) (τ : ℚ)
    (cs : List (CutQ (mixQ m τ).r)) (k s : ℕ) (q : TKey (Fin n) d) :
    doubled (mix m) (cs.map cut) k s (Keys.packKey q) =
      LA.mat (CritFPTAS.CompC.dblMat (mixQ m τ) cs k s q) := by
  have h₁ : Kron.rightKey k (Keys.packKey q) = Keys.packKey (keyDrop k q) :=
    Kron.rightKey_eq k q
  have h₂ : Kron.leftKey k (Keys.packKey q) = Keys.packKey (keyTake k q) :=
    Kron.leftKey_eq k q
  have h₃ : (Keys.packKey q).1 = q.1 := rfl
  rw [doubled,h₁,h₂,h₃,width_mixQ m τ,projected_eq m τ,CritFPTAS.CompC.dblMat]
  by_cases h : q.1 < s
  · rw [if_pos h,if_pos h,projected_eq m τ]
    exact Kron.mprod_eq (projMat (mixQ m τ) cs (keyDrop k q))
      (projMat (mixQ m τ) cs (keyTake k q))
  · rw [if_neg h,if_neg h,LA.ident_eq]
    exact Kron.mprod_eq (projMat (mixQ m τ) cs (keyDrop k q))
      (1 : ObjMerge.Core (mixQ m τ).r)

theorem unit_eq (a b : Fin r) : unit r a.val b.val = LA.vec (kronUnit a b) := by
  have hi : Index.prodRank r (a.val,b.val) = (finProdFinEquiv (a,b)).val := rfl
  rw [unit,hi,LA.unitVec_eq]
  simp only [Fin.val_inj]
  rfl

def job (f : RProd (Fin n) d) (cs : List (CutQ f.r)) (k s : ℕ)
    (o : ObjRepT (Fin n) d) : Eval.Job d :=
  ⟨n,f.r*f.r,o,fun i => CritFPTAS.CompC.dblMat f cs k s (o.ent.get i).1,
    kronV f.u f.u,s⟩

theorem matrices_eq (m : MixRepT (Fin n) d) (τ : ℚ)
    (cs : List (CutQ (mixQ m τ).r)) (k s : ℕ) (o : ObjRepT (Fin n) d) :
    matrices (mix m) (cs.map cut) k s (obj o) = Eval.mats (job (mixQ m τ) cs k s o).A := by
  change (o.ent.map ObjMerge.item).map (fun a => doubled (mix m) (cs.map cut) k s a.1) =
    List.ofFn (fun i : Fin o.ent.length =>
      LA.mat (CritFPTAS.CompC.dblMat (mixQ m τ) cs k s (o.ent.get i).1))
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_map,List.getElem_ofFn]
  have h : i < o.ent.length := by simpa only [List.length_ofFn] using hj
  exact doubled_eq m τ cs k s (o.ent.get ⟨i,h⟩).1

theorem prepare_eq (m : MixRepT (Fin n) d) (τ : ℚ)
    (cs : List (CutQ (mixQ m τ).r)) (k s : ℕ) (o : ObjRepT (Fin n) d) :
    prepare (mix m) (LA.vec (mixQ m τ).u) (cs.map cut) k s (obj o) =
      Eval.args (job (mixQ m τ) cs k s o) := by
  rw [prepare,matrices_eq m τ,width_mixQ m τ,Kron.vprod_eq] <;> rfl

theorem contract_eq (f : RProd (Fin n) d) (cs : List (CutQ f.r)) (k s : ℕ)
    (o : ObjRepT (Fin n) d) :
    contract f.r (obj o) (Eval.stage (job f cs k s o) s).2 =
      LA.mat (m := f.r) (n := f.r) (fun a b =>
        CritFPTAS.KLA.valQ o s (fun i => CritFPTAS.CompC.dblMat f cs k s (o.ent.get i).1)
          (kronV f.u f.u) (kronUnit a b)) := by
  rw [contract,LA.tabMat_eq]
  apply congrArg (LA.mat (m := f.r) (n := f.r))
  funext a b
  rw [unit_eq]
  exact Eval.finish_eq (job f cs k s o) (kronUnit a b)

end Spec

section Poly
variable {E : Type} {e : E ↪ List Bool} {r j k s a b : E → ℕ} {q : E → Keys.Key}
    {m : E → Mix} {u : E → Vec} {cs : E → List Cut} {o : E → Obj} {X : E → Mat}

theorem projection_poly (hr : ComputableInPolyTime r e encUnary)
    (hc : ComputableInPolyTime cs e encCuts) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun z => projection (r z) (cs z) (j z)) e encM := by
  have hi := LA.ident_poly hr
  have hd : ComputableInPolyTime (fun z => (LA.ident (r z),[])) e encCut := hi.prod (const [])
  have hv := listGetD_dyn hc (unary_sub' hj (const 1)) hd
  exact ite_decide (hj.decide_eq' (const 0)) hi (LA.sub_poly hi hv.fst')

theorem projected_poly (hm : ComputableInPolyTime m e encMix)
    (hc : ComputableInPolyTime cs e encCuts) (hq : ComputableInPolyTime q e Keys.encKey) :
    ComputableInPolyTime (fun z => projected (m z) (cs z) (q z)) e encM :=
  LA.mul_poly (width_poly hm) (core_poly hm hq) (projection_poly (width_poly hm) hc hq.fst')

theorem doubled_poly (hm : ComputableInPolyTime m e encMix)
    (hc : ComputableInPolyTime cs e encCuts) (hk : ComputableInPolyTime k e encUnary)
    (hs : ComputableInPolyTime s e encUnary) (hq : ComputableInPolyTime q e Keys.encKey) :
    ComputableInPolyTime (fun z => doubled (m z) (cs z) (k z) (s z) (q z)) e encM := by
  have hr := width_poly hm
  exact Kron.mprod_poly hr hr (projected_poly hm hc (Kron.rightKey_poly hk hq))
    (ite_decide (unary_lt' hq.fst' hs) (projected_poly hm hc (Kron.leftKey_poly hk hq))
      (LA.ident_poly hr))

theorem unit_poly (hr : ComputableInPolyTime r e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun z => unit (r z) (a z) (b z)) e encV :=
  LA.unitVec_poly (unary_mul' hr hr) (Index.prodRank_poly hr (ha.prod hb))

theorem prepare_poly (hm : ComputableInPolyTime m e encMix) (hu : ComputableInPolyTime u e encV)
    (hc : ComputableInPolyTime cs e encCuts) (hk : ComputableInPolyTime k e encUnary)
    (hs : ComputableInPolyTime s e encUnary) (ho : ComputableInPolyTime o e encObj) :
    ComputableInPolyTime (fun z => prepare (m z) (u z) (cs z) (k z) (s z) (o z)) e
      Eval.encArgs := by
  have hz := ComputableInPolyTime.fst e ObjMerge.encItem
  have hi := ComputableInPolyTime.snd e ObjMerge.encItem
  have ha := mapWithInput (f := fun z (i : ObjMerge.Item) => doubled (m z) (cs z) (k z) (s z) i.1)
    ho.snd'.fst' (doubled_poly (hm.comp hz) (hc.comp hz) (hk.comp hz) (hs.comp hz) hi.fst')
  have hr := width_poly hm
  exact ho.prod (ha.prod ((Kron.vprod_poly hr hr hu hu).prod hs))

theorem contract_poly (hr : ComputableInPolyTime r e encUnary)
    (ho : ComputableInPolyTime o e encObj) (hx : ComputableInPolyTime X e encM) :
    ComputableInPolyTime (fun z => contract (r z) (o z) (X z)) e encM := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hb := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  exact LA.tabMat_poly (f := fun z a b => Eval.finish (o z).2.2.2 (X z) (unit (r z) a b)) hr hr
    (Eval.finish_poly (ho.snd'.snd'.snd'.comp hz.fst') (hx.comp hz.fst')
      (unit_poly (hr.comp hz.fst') hz.snd' hb))

end Poly

#print axioms doubled_eq
#print axioms prepare_eq
#print axioms contract_eq
#print axioms prepare_poly
#print axioms contract_poly
end FPTASBoth.HardInput.Store.CompAlg.MixRow.Cov

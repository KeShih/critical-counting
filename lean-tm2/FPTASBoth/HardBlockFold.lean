import FPTASBoth.HardBlockRun

/-! Finish a joint term starting with the objective returned by
kronObjM. If there is one extra layer, contract it into the endpoint
before scaling. No assumption on the list of layer keys is needed. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT)
open CritFPTAS.MSARun
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (tabF_val sumF_val val_bind' pure_v mulQ_v addN_v)
open CriticalCounting.Walks.Solve (readM_val)

namespace FPTASBoth.HardInput.Store.Block
open ObjMerge (Item encItem item read_matrix)

def layer (l : List Item) (t i j : ℕ) : ℚ :=
  (l.map fun a => if a.1.1 = t then LA.readM a.2 i j else 0).sum

def foldVec (a : Obj) (t : ℕ) : Vec :=
  LA.tab a.1 fun j =>
    LA.sumQ a.1 fun i => LA.readV a.2.2.2 i * layer a.2.1 t i j

def foldLast (a : Obj) (t : ℕ) : Obj := (a.1, a.2.1, a.2.2.1, foldVec a t)

def finishTerm (a : Obj) (t h : ℕ) (σ : ℚ) : Obj :=
  scale σ (if h = t+1 then foldLast a t else a)

variable {n d : ℕ}

theorem layer_eq (a : ObjRepT (Fin n) d) (t : ℕ) (i j : Fin a.r) :
    layer (obj a).2.1 t i.val j.val =
      (a.ent.map fun p => if p.1.1 = t then p.2 i j else 0).sum := by
  simp only [layer, obj, List.map_map, Function.comp_def, Keys.packKey, read_matrix]

theorem foldVec_eq (a : ObjRepT (Fin n) d) (t : ℕ) :
    foldVec (obj a) t = LA.vec (a.foldE t) := by
  change LA.tab a.r (fun j => LA.sumQ a.r (fun i =>
    LA.readV (LA.vec a.e) i * layer (obj a).2.1 t i j)) = _
  rw [LA.tab_eq]
  refine congrArg (LA.vec (n := a.r)) ?_
  funext j
  simp only [LA.sumQ_eq, LA.readV_eq, layer_eq, ObjRepT.foldE]

theorem foldLast_eq (a : ObjRepT (Fin n) d) (t : ℕ) :
    foldLast (obj a) t = obj (a.foldLast t) := by
  rw [foldLast, foldVec_eq] <;> rfl

theorem foldLastM_val {V : Type} (a : ObjRepT V d) (t : ℕ) :
    (foldLastM a t).val = a.foldLast t := by
  simp only [foldLastM, foldEM, val_bind', pure_v, tabF_val, sumF_val, sumL_val, eqN_val,
    decide_eq_true_eq, apply_ite TimeM.val, readM_val, readF, mulQ_v, val_charge] <;> rfl

theorem finishTerm_eq (τ : CritFPTAS.I4.JTerm (Fin n) d) (a : ObjRepT (Fin n) d) :
    finishTerm (obj (CritFPTAS.I4.kronObj τ a)) τ.hU τ.h τ.σ =
      obj (ObjRepT.smulQ τ.σ (CritFPTAS.ContactAsm.contractQ τ a)) := by
  by_cases ht : τ.h = τ.hU + 1
  · simp only [finishTerm, CritFPTAS.ContactAsm.contractQ, if_pos ht, foldLast_eq, scale_eq]
  · simp only [finishTerm, CritFPTAS.ContactAsm.contractQ, if_neg ht, scale_eq]

/-- The exact last four binds of jtermQM after receiving the Kronecker objective. -/
def finishM {V : Type} (a : ObjRepT V d) (t h : ℕ) (σ : ℚ) : TimeM (ObjRepT V d) := do
  let t1 ← addN t 1
  let b ← eqN h t1
  let oc ← if b then foldLastM a t else pure a
  smulQM σ oc

theorem finishM_eq (a : ObjRepT (Fin n) d) (t h : ℕ) (σ : ℚ) :
    finishTerm (obj a) t h σ = obj (finishM a t h σ).val := by
  simp only [finishM, val_bind', addN_v, eqN_val, decide_eq_true_eq, finishTerm]
  by_cases ht : h = t+1
  · simp only [if_pos ht, val_bind', foldLastM_val, scaleM_val, foldLast_eq, scale_eq]
  · simp only [if_neg ht, val_bind', pure_v, scaleM_val, scale_eq]

section Poly
variable {X : Type} {e : X ↪ List Bool} {a : X → Obj} {l : X → List Item}
  {t h i j : X → ℕ} {σ : X → ℚ}

theorem layer_poly (hl : ComputableInPolyTime l e (encList encItem))
    (ht : ComputableInPolyTime t e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => layer (l x) (t x) (i x) (j x)) e encRat := by
  have hx := ComputableInPolyTime.fst e encItem
  have ha := ComputableInPolyTime.snd e encItem
  have hc := ha.fst'.fst'.decide_eq' (ht.comp hx)
  have hr := LA.readM_poly ha.snd' (hi.comp hx) (hj.comp hx)
  exact rat_sum.comp (mapWithInput
    (f := fun x (p : Item) => if p.1.1 = t x then LA.readM p.2 (i x) (j x) else 0)
    hl (ite_decide hc hr (ComputableInPolyTime.const 0)))

theorem foldVec_poly (ha : ComputableInPolyTime a e encObj)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => foldVec (a x) (t x)) e encV := by
  have hxj := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hi := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have ho := ha.comp hxj.fst'
  have he := LA.readV_poly ho.snd'.snd'.snd' hi
  have hk := layer_poly ho.snd'.fst' (ht.comp hxj.fst') hi hxj.snd'
  exact LA.tab_poly (f := fun x j => LA.sumQ (a x).1 fun i =>
      LA.readV (a x).2.2.2 i * layer (a x).2.1 (t x) i j) ha.fst'
    (LA.sumQ_poly (f := fun z : X × ℕ => fun i =>
      LA.readV (a z.1).2.2.2 i * layer (a z.1).2.1 (t z.1) i z.2)
      (ha.fst'.comp (ComputableInPolyTime.fst e encUnary)) (rat_mul' he hk))

theorem foldLast_poly (ha : ComputableInPolyTime a e encObj)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => foldLast (a x) (t x)) e encObj :=
  ha.fst'.prod (ha.snd'.fst'.prod (ha.snd'.snd'.fst'.prod (foldVec_poly ha ht)))

theorem finishTerm_poly (ha : ComputableInPolyTime a e encObj)
    (ht : ComputableInPolyTime t e encUnary) (hh : ComputableInPolyTime h e encUnary)
    (hσ : ComputableInPolyTime σ e encRat) :
    ComputableInPolyTime (fun x => finishTerm (a x) (t x) (h x) (σ x)) e encObj :=
  scale_poly hσ (ite_decide (hh.decide_eq' (unary_add' ht (ComputableInPolyTime.const 1)))
    (foldLast_poly ha ht) ha)

end Poly

theorem finishRun {E X : Type} {e : X ↪ List Bool} {ρ : E → X} {size : E → ℕ}
    {a : ∀ x, ObjRepT (Fin (size x)) d} {t h : E → ℕ} {σ : E → ℚ}
    (ha : Realize e ρ encObj (fun x => obj (a x)))
    (ht : Realize e ρ encUnary t) (hh : Realize e ρ encUnary h) (hσ : Realize e ρ encRat σ) :
    Run (α := fun x => ObjRepT (Fin (size x)) d) e ρ encObj (fun _ => obj)
      (fun x => finishM (a x) (t x) (h x) (σ x)) := by
  apply Run.of_value
  obtain ⟨_,ha,ea⟩ := ha
  obtain ⟨_,ht,et⟩ := ht
  obtain ⟨_,hh,eh⟩ := hh
  obtain ⟨_,hσ,eσ⟩ := hσ
  refine ⟨_,finishTerm_poly ha ht hh hσ,fun x => ?_⟩
  rw [ea x, et x, eh x, eσ x, finishM_eq]

#print axioms finishTerm_eq
#print axioms finishTerm_poly
#print axioms finishRun
end FPTASBoth.HardInput.Store.Block

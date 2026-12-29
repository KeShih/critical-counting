import FPTASBoth.HardTurn
import FPTASBoth.LA.Poly
import CritFPTAS.lopercN_mergeM_val
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-! Group objective entries exactly as LOT.ObjMerge.merge does. The key
list uses List.dedup, which keeps the last occurrence. Matrix dimensions
come from the objective's unary width, even for empty lists of entries. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (TKey Letter TrialReport MoveType ObjRepT)
namespace FPTASBoth.HardInput

variable {d n r : ℕ}

namespace Keys

private theorem opt_inj {A B : Type} {f : A → B} (hf : Function.Injective f) :
    Function.Injective (Option.map f) := by
  intro a b h
  cases a <;> cases b <;> simpa [hf.eq_iff] using h

private theorem list_inj {A B : Type} {f : A → B} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys <;> simpa using h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf h.1, ih h.2]

theorem packLetter_injective : Function.Injective (packLetter (d := d)) := by
  intro x y h
  exact (List.idxOf_inj (y := y) (CritFPTAS.KEnum.mem_lettersQ d x)).mp h

theorem packMove_injective : Function.Injective (packMove (n := n) (d := d)) := by
  have hv : Function.Injective (fun v : Fin n => v.val) := fun _ _ h => Fin.ext h
  have hp := opt_inj hv
  rintro ⟨p,u⟩ ⟨q,v⟩ h
  simpa only [packMove, Prod.mk.injEq, hp.eq_iff, packLetter_injective.eq_iff] using h

theorem packReading_injective : Function.Injective (packReading (n := n) (d := d)) := by
  have hp := opt_inj (packMove_injective (n := n) (d := d))
  rintro ⟨v,p⟩ ⟨w,q⟩ h
  simpa only [packReading, Prod.mk.injEq, Fin.val_inj, hp.eq_iff] using h

theorem packReport_injective : Function.Injective (packReport (n := n) (d := d)) :=
  list_inj packReading_injective

theorem packKey_injective : Function.Injective (packKey (n := n) (d := d)) := by
  have hv : Function.Injective (fun v : Fin n => v.val) := fun _ _ h => Fin.ext h
  have hp := opt_inj hv
  have hr := list_inj (packReport_injective (n := n) (d := d))
  rintro ⟨i,p,v,u,a⟩ ⟨j,q,w,z,b⟩ h
  simpa only [packKey, Prod.mk.injEq, Fin.val_inj, hp.eq_iff, hr.eq_iff,
    packLetter_injective.eq_iff] using h

/-- Compare packed keys by their injective binary encoding. -/
scoped instance instDecidableEqKey : DecidableEq Key := fun a b =>
  if h : encKey a = encKey b then isTrue (encKey.injective h)
  else isFalse (fun hab => h (congrArg encKey hab))

theorem test_eq (x y : TKey (Fin n) d) :
    decide (packKey x = packKey y) = decide (x = y) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, packKey_injective.eq_iff]

end Keys

namespace Store.ObjMerge
open Keys

abbrev Item := Key × Mat
abbrev encItem : Item ↪ List Bool := encProd encKey encM
abbrev Core (r : ℕ) := Matrix (Fin r) (Fin r) ℚ

def item (a : TKey (Fin n) d × Core r) : Item := (packKey a.1, matrix a.2)

def distinct (l : List Item) : List Key := (l.map Prod.fst).dedup

def selectKey (l : List Item) (k : Key) : List Item :=
  l.filter fun a => decide (a.1 = k)

def sumCores (r : ℕ) (l : List Item) : Mat :=
  LA.tabMat r r fun i j => (l.map fun a => LA.readM a.2 i j).sum

def grouped (o : Obj) (k : Key) : Item :=
  (k, sumCores o.1 (selectKey o.2.1 k))

def merge (o : Obj) : Obj :=
  (o.1, (distinct o.2.1).map (grouped o), o.2.2)

/-- Distinct keys in precisely the order of the typed objective. -/
theorem distinct_eq (l : List (TKey (Fin n) d × Core r)) :
    distinct (l.map item) = (l.map Prod.fst).dedup.map packKey := by
  have h : (l.map item).map Prod.fst = (l.map Prod.fst).map packKey := by
    simp only [List.map_map] <;> rfl
  rw [distinct,h,List.dedup_map_of_injective packKey_injective]

theorem selectKey_eq (l : List (TKey (Fin n) d × Core r)) (k : TKey (Fin n) d) :
    selectKey (l.map item) (packKey k) = (l.filter fun a => decide (a.1 = k)).map item := by
  rw [selectKey, List.filter_map]
  apply congrArg (List.map item)
  exact List.filter_congr (fun a _ => test_eq a.1 k)

theorem read_matrix (A : Core r) (i j : Fin r) :
    LA.readM (matrix A) i.val j.val = A i j := LA.readM_eq A i j

theorem sumCores_eq (l : List (TKey (Fin n) d × Core r)) :
    sumCores r (l.map item) = matrix (l.map Prod.snd).sum := by
  rw [sumCores, LA.tabMat_eq]
  refine congrArg (LA.mat (m := r) (n := r)) ?_
  funext i j
  rw [CritFPTAS.LOPerc.N.mgv_list_sum_snd_apply]
  simp only [List.map_map, Function.comp_def, item, read_matrix]

/-- This is equality of the complete stored objective. It preserves both
endpoint vectors and every entry, even when the width or the entry count is zero. -/
theorem merge_eq (o : ObjRepT (Fin n) d) :
    merge (obj o) = obj (CritFPTAS.LOT.ObjMerge.merge o) := by
  let collect (k : TKey (Fin n) d) : TKey (Fin n) d × Core o.r :=
    (k, ((o.ent.filter fun a => decide (a.1 = k)).map Prod.snd).sum)
  have h : (distinct (o.ent.map item)).map (grouped (obj o)) =
      ((o.ent.map Prod.fst).dedup.map collect).map item := by
    rw [distinct_eq, List.map_map, List.map_map]
    apply List.map_congr_left
    intro k _
    change (packKey k, sumCores o.r (selectKey (o.ent.map item) (packKey k))) =
      (packKey k, matrix ((o.ent.filter fun a => decide (a.1 = k)).map Prod.snd).sum)
    rw [selectKey_eq, sumCores_eq]
  exact congrArg (fun l => (o.r,l,List.ofFn o.f,List.ofFn o.e)) h

theorem mergeM_eq (ce : ℕ) (o : ObjRepT (Fin n) d) :
    merge (obj o) = obj (CritFPTAS.LOPerc.mergeM ce o).val := by
  rw [CritFPTAS.LOPerc.N.mergeM_val, merge_eq]

theorem length_eq (o : ObjRepT (Fin n) d) :
    (merge (obj o)).2.1.length = (o.ent.map Prod.fst).dedup.length := by
  rw [merge_eq]
  simp only [obj, CritFPTAS.LOT.ObjMerge.merge, List.length_map]

section Poly
variable {X : Type} {e : X ↪ List Bool} {l : X → List Item} {k : X → Key} {w : X → ℕ}

theorem distinct_poly (hl : ComputableInPolyTime l e (encList encItem)) :
    ComputableInPolyTime (fun x => distinct (l x)) e (encList encKey) :=
  dedup ((ComputableInPolyTime.map (ComputableInPolyTime.fst encKey encM)).comp hl)

theorem selectKey_poly (hl : ComputableInPolyTime l e (encList encItem))
    (hk : ComputableInPolyTime k e encKey) :
    ComputableInPolyTime (fun x => selectKey (l x) (k x)) e (encList encItem) :=
  filterWith (decide_eq' (ComputableInPolyTime.snd encKey encItem).fst'
    (ComputableInPolyTime.fst encKey encItem)) hk hl

/-- Each matrix cell needs one rational list sum. The general input may
be ragged, in which case readM supplies zero for an absent cell. -/
theorem sumCores_poly (hw : ComputableInPolyTime w e encUnary)
    (hl : ComputableInPolyTime l e (encList encItem)) :
    ComputableInPolyTime (fun x => sumCores (w x) (l x)) e encM := by
  have hp := ComputableInPolyTime.fst (encProd encUnary encUnary) encItem
  have ht := ComputableInPolyTime.snd (encProd encUnary encUnary) encItem
  have hcell := LA.readM_poly ht.snd' hp.fst' hp.snd'
  have hx := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hi := hx.snd'.prod (ComputableInPolyTime.snd (encProd e encUnary) encUnary)
  exact LA.tabMat_poly (f := fun x i j => ((l x).map fun a => LA.readM a.2 i j).sum)
    hw hw (rat_sum.comp (mapWith hcell hi (hl.comp hx.fst')))

theorem grouped_poly :
    ComputableInPolyTime (fun p : Obj × Key => grouped p.1 p.2) (encProd encObj encKey) encItem := by
  have ho := ComputableInPolyTime.fst encObj encKey
  have hk := ComputableInPolyTime.snd encObj encKey
  exact hk.prod (sumCores_poly ho.fst' (selectKey_poly ho.snd'.fst' hk))

theorem merge_poly : ComputableInPolyTime merge encObj encObj := by
  have h : ComputableInPolyTime (fun o : Obj => o) encObj encObj := ComputableInPolyTime.id'
  exact h.fst'.prod ((mapWith grouped_poly h (distinct_poly h.snd'.fst')).prod h.snd'.snd')

end Poly

theorem realize {E A : Type} {eA : A ↪ List Bool} {ρ : E → A} {size : E → ℕ}
    {o : (x : E) → ObjRepT (Fin (size x)) d}
    (h : Realize eA ρ encObj (fun x => obj (o x))) :
    Realize eA ρ encObj (fun x => obj (CritFPTAS.LOT.ObjMerge.merge (o x))) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,merge_poly.comp hp,fun x => (congrArg merge (he x)).trans (merge_eq (o x))⟩

theorem row_realize (K : CritFPTAS.MSA.MSAConsts d) (b : Bool) :
    Realize (encProd encRow encObj) (fun z => (rowInput K z,obj (contact K b z)))
      encObj (fun z => obj (CritFPTAS.LOT.ObjMerge.merge (contact K b z))) :=
  ⟨_,merge_poly.comp (ComputableInPolyTime.snd encRow encObj),fun z => merge_eq (contact K b z)⟩

end Store.ObjMerge

#print axioms Keys.packLetter_injective
#print axioms Keys.packMove_injective
#print axioms Keys.packReading_injective
#print axioms Keys.packReport_injective
#print axioms Keys.packKey_injective
#print axioms Keys.test_eq
#print axioms Store.ObjMerge.distinct_eq
#print axioms Store.ObjMerge.selectKey_eq
#print axioms Store.ObjMerge.read_matrix
#print axioms Store.ObjMerge.sumCores_eq
#print axioms Store.ObjMerge.merge_eq
#print axioms Store.ObjMerge.mergeM_eq
#print axioms Store.ObjMerge.length_eq
#print axioms Store.ObjMerge.distinct_poly
#print axioms Store.ObjMerge.selectKey_poly
#print axioms Store.ObjMerge.sumCores_poly
#print axioms Store.ObjMerge.grouped_poly
#print axioms Store.ObjMerge.merge_poly
#print axioms Store.ObjMerge.realize
#print axioms Store.ObjMerge.row_realize

end FPTASBoth.HardInput

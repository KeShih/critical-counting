import FPTASBoth.HardMerge
import CritFPTAS.KLAMirror

/-! Objective and component lookups. Indexed reads use their Fin index on
actual objectives. A component returns the first matching matrix and a zero
matrix of the component's own width when the requested key is absent. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT TKey CPRepT CEntry)
namespace FPTASBoth.HardInput.Store.ObjMerge
open Keys

variable {n d : ℕ}

def dummy : Item := ((0,none,0,0,[]),[])

def itemAt (o : Obj) (i : ℕ) : Item := o.2.1.getD i dummy

theorem itemAt_eq (o : ObjRepT (Fin n) d) (i : Fin o.ent.length) :
    itemAt (obj o) i.val = item (o.ent.get i) := by
  change (o.ent.map item).getD i.val dummy = _
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using i.isLt),
    List.getElem_map] <;> rfl

def coreAt (o : Obj) (j i : ℕ) : Mat :=
  if decide ((itemAt o i).1.1 = j) then (itemAt o i).2 else LA.zeroMat o.1 o.1

theorem coreAt_eq (o : ObjRepT (Fin n) d) (j : ℕ) (i : Fin o.ent.length) :
    coreAt (obj o) j i.val = matrix (CritFPTAS.KLA.coreQ o j i) := by
  rw [coreAt, itemAt_eq]
  change (if decide ((o.ent.get i).1.1 = j) then matrix (o.ent.get i).2
    else LA.zeroMat o.r o.r) = _
  by_cases h : (o.ent.get i).1.1 = j
  · have he : CritFPTAS.KLA.coreQ o j i = (o.ent.get i).2 := by
      funext p q
      simp only [CritFPTAS.KLA.coreQ,if_pos h]
    rw [if_pos (decide_eq_true h), he]
  · have he : CritFPTAS.KLA.coreQ o j i = 0 := by
      funext p q
      simp only [CritFPTAS.KLA.coreQ,if_neg h,Matrix.zero_apply]
    rw [if_neg (by simpa using h), he]
    exact LA.zeroMat_eq _ _

theorem coreEntryM_eq (o : ObjRepT (Fin n) d) (j : ℕ) (i : Fin o.ent.length) (p q : Fin o.r) :
    LA.readM (coreAt (obj o) j i.val) p.val q.val =
      (CritFPTAS.KLA.coreEntryM o j i p q).val := by
  rw [coreAt_eq, read_matrix, CritFPTAS.KLA.coreEntryM_val]

def firstMat (r : ℕ) (l : List Entry) (k : Key) : Mat :=
  ((l.filter fun a => decide (a.1 = k)).map fun a => a.2.1).getD 0 (LA.zeroMat r r)

def lookup (c : Comp) (k : Key) : Mat := firstMat c.1 c.2.1 k

private theorem firstMat_eq {r : ℕ} (l : List (CEntry (Fin n) d r)) (k : TKey (Fin n) d) :
    firstMat r (l.map entry) (packKey k) =
      matrix (match l.find? (fun a => decide (a.key = k)) with
        | some a => a.A
        | none => (0 : Core r)) := by
  induction l with
  | nil => exact LA.zeroMat_eq _ _
  | cons x xs ih =>
    have hx : decide ((entry x).1 = packKey k) = decide (x.key = k) := test_eq x.key k
    rw [firstMat, List.map_cons, List.filter_cons, List.find?_cons, hx]
    by_cases he : x.key = k
    · simp only [he, decide_true, ↓reduceIte, List.map_cons] <;> rfl
    · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem lookup_eq (c : CPRepT (Fin n) d) (k : TKey (Fin n) d) :
    lookup (comp c) (packKey k) = matrix (c.mat k) := by
  refine (firstMat_eq c.ent k).trans ?_
  unfold CritFPTAS.CPRepT.mat
  cases c.ent.find? (fun a => decide (a.key = k)) <;> rfl

theorem matM_eq (ce : ℕ) (c : CPRepT (Fin n) d) (k : TKey (Fin n) d) :
    lookup (comp c) (packKey k) = matrix (CritFPTAS.KLA.matM ce c k).val := by
  rw [lookup_eq, CritFPTAS.KLA.matM_val]

/-- Repeated queries are retained as in KLA.entMats. -/
def entMats (o : Obj) (c : Comp) : List Mat :=
  o.2.1.map fun a => lookup c a.1

theorem entMats_eq (o : ObjRepT (Fin n) d) (c : CPRepT (Fin n) d) :
    entMats (obj o) (comp c) =
      List.ofFn (fun i => matrix (CritFPTAS.KLA.entMats o c i)) := by
  change (o.ent.map item).map (fun a => lookup (comp c) a.1) = _
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map, List.getElem_map, List.getElem_ofFn]
  have h : i < o.ent.length := by simpa only [List.length_ofFn] using hj
  exact lookup_eq c (o.ent.get ⟨i,h⟩).1

theorem entMatsM_eq (ce : ℕ) (o : ObjRepT (Fin n) d) (c : CPRepT (Fin n) d) :
    entMats (obj o) (comp c) =
      List.ofFn (fun i => matrix ((CritFPTAS.KLA.entMatsM ce o c).val i)) := by
  rw [CritFPTAS.KLA.entMatsM_val, entMats_eq]

section Poly
variable {X : Type} {e : X ↪ List Bool} {o : X → Obj} {c : X → Comp}
    {i j p q : X → ℕ} {k : X → Key}

theorem itemAt_poly (ho : ComputableInPolyTime o e encObj)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => itemAt (o x) (i x)) e encItem :=
  listGetDWithInput ho.snd'.fst' hi dummy

theorem coreAt_poly (ho : ComputableInPolyTime o e encObj)
    (hj : ComputableInPolyTime j e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => coreAt (o x) (j x) (i x)) e encM := by
  have ha := itemAt_poly ho hi
  exact ComputableInPolyTime.ite (decide_eq' ha.fst'.fst' hj) ha.snd'
    (LA.zeroMat_poly ho.fst' ho.fst')

theorem coreEntry_poly (ho : ComputableInPolyTime o e encObj)
    (hj : ComputableInPolyTime j e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hp : ComputableInPolyTime p e encUnary) (hq : ComputableInPolyTime q e encUnary) :
    ComputableInPolyTime (fun x => LA.readM (coreAt (o x) (j x) (i x)) (p x) (q x)) e encRat :=
  LA.readM_poly (coreAt_poly ho hj hi) hp hq

theorem lookup_poly (hc : ComputableInPolyTime c e encComp)
    (hk : ComputableInPolyTime k e encKey) :
    ComputableInPolyTime (fun x => lookup (c x) (k x)) e encM := by
  have hm := filterWith (decide_eq' (ComputableInPolyTime.snd encKey encEntry).fst'
    (ComputableInPolyTime.fst encKey encEntry)) hk hc.snd'.fst'
  have ha := (ComputableInPolyTime.snd encKey (encProd encM (encProd encM encV))).fst'
  exact listGetD_dyn ((ComputableInPolyTime.map ha).comp hm) (const 0)
    (LA.zeroMat_poly hc.fst' hc.fst')

theorem entMats_poly (ho : ComputableInPolyTime o e encObj)
    (hc : ComputableInPolyTime c e encComp) :
    ComputableInPolyTime (fun x => entMats (o x) (c x)) e (encList encM) :=
  mapWith (lookup_poly (ComputableInPolyTime.fst encComp encItem)
    (ComputableInPolyTime.snd encComp encItem).fst') hc ho.snd'.fst'

end Poly

theorem entMats_realize {E A : Type} {eA : A ↪ List Bool} {ρ : E → A} {size : E → ℕ}
    {o : (x : E) → ObjRepT (Fin (size x)) d} {c : (x : E) → CPRepT (Fin (size x)) d}
    (ho : Realize eA ρ encObj (fun x => obj (o x)))
    (hc : Realize eA ρ encComp (fun x => comp (c x))) :
    Realize eA ρ (encList encM)
      (fun x => List.ofFn fun i => matrix (CritFPTAS.KLA.entMats (o x) (c x) i)) := by
  obtain ⟨a,ha,he⟩ := ho
  obtain ⟨b,hb,hf⟩ := hc
  refine ⟨_,entMats_poly ha hb,?_⟩
  intro x
  rw [he x,hf x,entMats_eq]

#print axioms itemAt_eq
#print axioms coreAt_eq
#print axioms coreEntryM_eq
#print axioms lookup_eq
#print axioms matM_eq
#print axioms entMats_eq
#print axioms entMatsM_eq
#print axioms itemAt_poly
#print axioms coreAt_poly
#print axioms coreEntry_poly
#print axioms lookup_poly
#print axioms entMats_poly
#print axioms entMats_realize

end FPTASBoth.HardInput.Store.ObjMerge

import FPTASBoth.HardProblem

/-! Arbitrary reads from a directed problem. No live-context hypothesis is
required, even for the row with predecessor none at a non-root vertex. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem slotList)
namespace FPTASBoth.HardInput.Problem

def root (r : Raw) := r.1.1.1
def remaining (r : Raw) := r.1.1.2
def size (r : Raw) := r.1.2.length
def vertices (r : Raw) := List.range (size r)
def preds (r : Raw) := optionList (size r)
def member (r : Raw) (v : ℕ) := decide (v ∈ remaining r)
def adj (r : Raw) (v w : ℕ) := decide (w ∈ allNbr r.1 v)
def slots (r : Raw) (v : ℕ) (p : Flag) : List Flag :=
  (r.2.getD (idx p) []).getD v []
def slot (r : Raw) (v : ℕ) (p : Flag) (j : ℕ) : Flag :=
  (slots r v p).getD j (false,0)
def withDefault (f : Flag) (fallback : ℕ) := if f.1 then f.2 else fallback

section Spec
variable {n d : ℕ} (P : DirectedProblem (Fin n) d) (v w : Fin n) (p : Option (Fin n))

theorem root_eq : root (pack P) = P.root.val := rfl

theorem remaining_eq : remaining (pack P) = (ordered P.S).map Fin.val := rfl

theorem card_eq : (remaining (pack P)).length = P.S.card := by
  rw [remaining_eq,List.length_map,ordered_card]

theorem size_eq : size (pack P) = n := base_size P

theorem vertices_eq : vertices (pack P) = (List.finRange n).map Fin.val := by
  rw [vertices,size_eq,finRange_eq]

theorem preds_eq : preds (pack P) = (options n).map flag := by
  rw [preds,size_eq,optionList_eq]

theorem member_eq : member (pack P) v.val = decide (v ∈ P.S) := by
  rw [Bool.eq_iff_iff,member,remaining_eq,decide_eq_true_eq,decide_eq_true_eq,mem_ordered]

theorem adj_eq : adj (pack P) v.val w.val = decide (P.G.Adj v w) := by
  change decide (w.val ∈ allNbr (base P) v.val) = _
  rw [Bool.eq_iff_iff, allNbr_eq, decide_eq_true_eq, decide_eq_true_eq, mem_vals]
  simp [nbr]

theorem slots_eq : slots (pack P) v.val (flag p) = vector P v p := by
  change (((options n).map fun q => tab fun x => vector P x q).getD (idx (flag p)) []).getD
    v.val [] = _
  rw [options_read]
  exact tab_read (fun x => vector P x p) v []

theorem slot_eq (j : Fin d) : slot (pack P) v.val (flag p) j.val = flag (P.slots v p j) := by
  rw [slot,slots_eq]
  exact tab_read (fun i => flag (P.slots v p i)) j (false,0)

theorem slot_overflow (i : ℕ) (h : d ≤ i) : slot (pack P) v.val (flag p) i = (false,0) := by
  rw [slot,slots_eq]
  apply List.getD_eq_default
  simpa only [vector,tab,List.length_map,List.length_finRange] using h

theorem withDefault_eq (p : Option (Fin n)) (u : Fin n) :
    withDefault (flag p) u.val = (p.getD u).val := by
  cases p <;> rfl

theorem slot_default_eq (j : Fin d) (u : Fin n) :
    withDefault (slot (pack P) v.val (flag p) j.val) u.val = ((P.slots v p j).getD u).val := by
  rw [slot_eq,withDefault_eq]

end Spec

section Poly
variable {A : Type} {e : A ↪ List Bool} {r : A → Raw} {p : A → Flag} {v w j : A → ℕ}

theorem rootPoly : ComputableInPolyTime root encRaw encUnary := by
  have h : ComputableInPolyTime (fun r : Raw => r) encRaw encRaw := ComputableInPolyTime.id'
  exact h.fst'.fst'.fst'

theorem remainingPoly : ComputableInPolyTime remaining encRaw encVertices := by
  have h : ComputableInPolyTime (fun r : Raw => r) encRaw encRaw := ComputableInPolyTime.id'
  exact h.fst'.fst'.snd'

theorem sizePoly : ComputableInPolyTime size encRaw encUnary := by
  have h : ComputableInPolyTime (fun r : Raw => r) encRaw encRaw := ComputableInPolyTime.id'
  exact length_list' h.fst'.snd'

theorem verticesPoly : ComputableInPolyTime vertices encRaw encVertices := unary_range' sizePoly

theorem predsPoly : ComputableInPolyTime preds encRaw (encList encFlag) := optionListPoly sizePoly

theorem memberPoly (hr : ComputableInPolyTime r e encRaw)
    (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun x => member (r x) (v x)) e encBool :=
  decide_mem (remainingPoly.comp hr) hv

theorem adjPoly (hr : ComputableInPolyTime r e encRaw)
    (hv : ComputableInPolyTime v e encUnary) (hw : ComputableInPolyTime w e encUnary) :
    ComputableInPolyTime (fun x => adj (r x) (v x) (w x)) e encBool :=
  decide_mem (allNbrPoly hr.fst' hv) hw

theorem idxPoly (hp : ComputableInPolyTime p e encFlag) :
    ComputableInPolyTime (fun x => idx (p x)) e encUnary :=
  ComputableInPolyTime.ite hp.fst' (unary_add' hp.snd' (const 1)) (const 0)

theorem slotsPoly (hr : ComputableInPolyTime r e encRaw)
    (hv : ComputableInPolyTime v e encUnary) (hp : ComputableInPolyTime p e encFlag) :
    ComputableInPolyTime (fun x => slots (r x) (v x) (p x)) e (encList encFlag) :=
  listGetDWithInput (listGetDWithInput hr.snd' (idxPoly hp) []) hv []

theorem slotPoly (hr : ComputableInPolyTime r e encRaw)
    (hv : ComputableInPolyTime v e encUnary) (hp : ComputableInPolyTime p e encFlag)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => slot (r x) (v x) (p x) (j x)) e encFlag :=
  listGetDWithInput (slotsPoly hr hv hp) hj (false,0)

theorem withDefaultPoly (hp : ComputableInPolyTime p e encFlag)
    (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun x => withDefault (p x) (v x)) e encUnary :=
  ComputableInPolyTime.ite hp.fst' hp.snd' hv

end Poly

section Reads
variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {n : E → ℕ} {d : ℕ}
    {P : ∀ x, DirectedProblem (Fin (n x)) d} {v w : ∀ x, Fin (n x)}
    {p : ∀ x, Option (Fin (n x))} {j : E → Fin d}

theorem readProblem {a : E → Visit d} (h : Realize e ρ encQuery (fun x => address (a x))) :
    Realize e ρ encRaw (fun x => pack (problem (a x))) := by
  simpa only [preprocess_eq] using h.post (preprocessPoly d)

theorem readRoot (hr : Realize e ρ encRaw (fun x => pack (P x))) :
    Realize e ρ encUnary (fun x => (P x).root.val) :=
  hr.post rootPoly

theorem readRemaining (hr : Realize e ρ encRaw (fun x => pack (P x))) :
    Realize e ρ encVertices (fun x => (ordered (P x).S).map Fin.val) :=
  hr.post remainingPoly

theorem readCard (hr : Realize e ρ encRaw (fun x => pack (P x))) :
    Realize e ρ encUnary (fun x => (P x).S.card) := by
  simpa only [card_eq] using hr.post (length_list' remainingPoly)

theorem readSize (hr : Realize e ρ encRaw (fun x => pack (P x))) :
    Realize e ρ encUnary n := by
  simpa only [size_eq] using hr.post sizePoly

theorem readVertices (hr : Realize e ρ encRaw (fun x => pack (P x))) :
    Realize e ρ encVertices (fun x => (List.finRange (n x)).map Fin.val) := by
  simpa only [vertices_eq] using hr.post verticesPoly

theorem readPreds (hr : Realize e ρ encRaw (fun x => pack (P x))) :
    Realize e ρ (encList encFlag) (fun x => (options (n x)).map flag) := by
  simpa only [preds_eq] using hr.post predsPoly

theorem readMember (hr : Realize e ρ encRaw (fun x => pack (P x)))
    (hv : Realize e ρ encUnary (fun x => (v x).val)) :
    Realize e ρ encBool (fun x => decide (v x ∈ (P x).S)) := by
  obtain ⟨r,hr,er⟩ := hr
  obtain ⟨u,hu,eu⟩ := hv
  refine ⟨_,memberPoly hr hu,fun x => ?_⟩
  change member (r (ρ x)) (u (ρ x)) = _
  rw [er,eu,member_eq]

theorem readAdj (hr : Realize e ρ encRaw (fun x => pack (P x)))
    (hv : Realize e ρ encUnary (fun x => (v x).val))
    (hw : Realize e ρ encUnary (fun x => (w x).val)) :
    Realize e ρ encBool (fun x => decide ((P x).G.Adj (v x) (w x))) := by
  obtain ⟨r,hr,er⟩ := hr
  obtain ⟨u,hu,eu⟩ := hv
  obtain ⟨y,hy,ey⟩ := hw
  refine ⟨_,adjPoly hr hu hy,fun x => ?_⟩
  change adj (r (ρ x)) (u (ρ x)) (y (ρ x)) = _
  rw [er,eu,ey,adj_eq]

theorem readNeighbors (hr : Realize e ρ encRaw (fun x => pack (P x)))
    (hv : Realize e ρ encUnary (fun x => (v x).val)) :
    Realize e ρ encVertices (fun x => (nbr (P x) (v x)).map Fin.val) := by
  obtain ⟨r,hr,er⟩ := hr
  obtain ⟨u,hu,eu⟩ := hv
  refine ⟨_,allNbrPoly hr.fst' hu,fun x => ?_⟩
  change allNbr (r (ρ x)).1 (u (ρ x)) = _
  rw [er,eu]
  exact allNbr_eq (P x) (v x)

theorem readFull (hr : Realize e ρ encRaw (fun x => pack (P x)))
    (hv : Realize e ρ encUnary (fun x => (v x).val))
    (hp : Realize e ρ encFlag (fun x => flag (p x))) :
    Realize e ρ encVertices
      (fun x => (slotList (nbr (P x)) (P x).S (v x) (p x)).map Fin.val) := by
  obtain ⟨r,hr,er⟩ := hr
  obtain ⟨u,hu,eu⟩ := hv
  obtain ⟨q,hq,eq⟩ := hp
  refine ⟨_,fullPoly hr.fst' hu hq,fun x => ?_⟩
  change full (r (ρ x)).1 (u (ρ x)) (q (ρ x)) = _
  rw [er,eu,eq]
  exact full_eq (P x) (v x) (p x)

theorem readSlots (hr : Realize e ρ encRaw (fun x => pack (P x)))
    (hv : Realize e ρ encUnary (fun x => (v x).val))
    (hp : Realize e ρ encFlag (fun x => flag (p x))) :
    Realize e ρ (encList encFlag) (fun x => vector (P x) (v x) (p x)) := by
  obtain ⟨r,hr,er⟩ := hr
  obtain ⟨u,hu,eu⟩ := hv
  obtain ⟨q,hq,eq⟩ := hp
  refine ⟨_,slotsPoly hr hu hq,fun x => ?_⟩
  change slots (r (ρ x)) (u (ρ x)) (q (ρ x)) = _
  rw [er,eu,eq,slots_eq]

theorem readSlot (hr : Realize e ρ encRaw (fun x => pack (P x)))
    (hv : Realize e ρ encUnary (fun x => (v x).val))
    (hp : Realize e ρ encFlag (fun x => flag (p x)))
    (hj : Realize e ρ encUnary (fun x => (j x).val)) :
    Realize e ρ encFlag (fun x => flag ((P x).slots (v x) (p x) (j x))) := by
  obtain ⟨r,hr,er⟩ := hr
  obtain ⟨u,hu,eu⟩ := hv
  obtain ⟨q,hq,eq⟩ := hp
  obtain ⟨i,hi,ei⟩ := hj
  refine ⟨_,slotPoly hr hu hq hi,fun x => ?_⟩
  change slot (r (ρ x)) (u (ρ x)) (q (ρ x)) (i (ρ x)) = _
  rw [er,eu,eq,ei,slot_eq]

theorem readDefault (hp : Realize e ρ encFlag (fun x => flag (p x)))
    (hv : Realize e ρ encUnary (fun x => (v x).val)) :
    Realize e ρ encUnary (fun x => ((p x).getD (v x)).val) := by
  obtain ⟨q,hq,eq⟩ := hp
  obtain ⟨u,hu,eu⟩ := hv
  refine ⟨_,withDefaultPoly hq hu,fun x => ?_⟩
  change withDefault (q (ρ x)) (u (ρ x)) = _
  rw [eq,eu,withDefault_eq]

end Reads

#print axioms readProblem
#print axioms readCard
#print axioms readAdj
#print axioms readFull
#print axioms readSlot
#print axioms readDefault
end FPTASBoth.HardInput.Problem

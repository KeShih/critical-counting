import FPTASBoth.HardQuery
import Mathlib.Data.List.GetD

/-! Materialize a directed query. The predecessor options are indexed in the
order none, some 0, ..., some (n-1), including contexts that are never live.
The raw graph retains all neighbours even where a slot vector is shorter. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem slotList)
open CritFPTAS.MSA.FPTASInputQ (nblOf nblOf_mem)

namespace FPTASBoth.HardInput.Problem

abbrev Flag := Bool × ℕ
abbrev encFlag : Flag ↪ List Bool := encProd encBool encUnary
abbrev encVertices := encList encUnary

/-- The root, the remaining vertices in increasing order, and the full rows of G. -/
abbrev Base := (ℕ × List ℕ) × List (List ℕ)
abbrev encBase : Base ↪ List Bool :=
  encProd (encProd encUnary encVertices) (encList encVertices)

/-- First index by predecessor option, then current vertex, then slot. -/
abbrev Matrix := List (List (List Flag))
abbrev encMatrix : Matrix ↪ List Bool := encList (encList (encList encFlag))
abbrev Raw := Base × Matrix
abbrev encRaw : Raw ↪ List Bool := encProd encBase encMatrix

variable {n d : ℕ}

def flag : Option (Fin n) → Flag
  | none => (false,0)
  | some x => (true,x.val)

def tab {B : Type} (f : Fin n → B) := (List.finRange n).map f
def options (n : ℕ) : List (Option (Fin n)) := none :: (List.finRange n).map some

theorem tab_read {B : Type} (f : Fin n → B) (i : Fin n) (b : B) :
    (tab f).getD i.val b = f i := by
  unfold tab
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_map, List.getElem_finRange] <;> rfl

theorem tab_eq {B : Type} (g : ℕ → B) (f : Fin n → B) (h : ∀ i : Fin n, g i.val = f i) :
    (List.range n).map g = tab f := by
  rw [← finRange_eq, List.map_map]
  exact List.map_congr_left fun i _ => h i

def idx (p : Flag) := if p.1 then p.2 + 1 else 0

theorem options_read {B : Type} (f : Option (Fin n) → B) (p : Option (Fin n)) (b : B) :
    ((options n).map f).getD (idx (flag p)) b = f p := by
  cases p with
  | none => rfl
  | some i =>
    rw [options, List.map_cons, List.map_map]
    exact tab_read (f ∘ some) i b

def ordered (S : Finset (Fin n)) := (List.finRange n).filter fun x => decide (x ∈ S)
def nbr (P : DirectedProblem (Fin n) d) (v : Fin n) :=
  (List.finRange n).filter fun w => decide (P.G.Adj v w)

def base (P : DirectedProblem (Fin n) d) : Base :=
  ((P.root.val, (ordered P.S).map Fin.val), tab fun v => (nbr P v).map Fin.val)

def vector (P : DirectedProblem (Fin n) d) (v : Fin n) (p : Option (Fin n)) :=
  tab fun j => flag (P.slots v p j)

/-- This description uses only the fields of an arbitrary directed problem. -/
def pack (P : DirectedProblem (Fin n) d) : Raw :=
  (base P, (options n).map fun p => tab fun v => vector P v p)

theorem ordered_set (S : Finset (Fin n)) : (ordered S).toFinset = S := by
  ext i
  simp [ordered]

theorem ordered_card (S : Finset (Fin n)) : (ordered S).length = S.card := by
  have h : (ordered S).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup h, ordered_set]

theorem mem_vals (v : Fin n) (l : List (Fin n)) : v.val ∈ l.map Fin.val ↔ v ∈ l :=
  List.mem_map_of_injective Fin.val_injective

theorem mem_ordered (v : Fin n) (S : Finset (Fin n)) :
    v.val ∈ (ordered S).map Fin.val ↔ v ∈ S := by
  rw [mem_vals]
  simp [ordered]

/-! Construction from an address. -/

def keep (q : Query) (w : ℕ) : Bool :=
  decide (q.1.2 < w) && (decide (q.2 ≤ w) || !(decide (w ∈ row q.1.1 q.1.2)))

def initial (q : Query) : Base :=
  ((q.2, (List.range q.1.1.1).filter (keep q)), rows q.1.1)

def allNbr (b : Base) (v : ℕ) := b.2.getD v []

/-- Unpadded rows. At an arrival the predecessor alone is removed.
In the absence of a predecessor, retain exactly the neighbours in S. -/
def full (b : Base) (v : ℕ) (p : Flag) : List ℕ :=
  if p.1 then (allNbr b v).filter fun w => decide (w ≠ p.2)
  else (allNbr b v).filter fun w => decide (w ∈ b.1.2)

def atIndex (l : List ℕ) (j : ℕ) : Flag :=
  (decide (j < l.length), l.getD j 0)

def optionList (n : ℕ) : List Flag :=
  (false,0) :: (List.range n).map fun i => (true,i)

def padded (d : ℕ) (b : Base) (p : Flag) (v : ℕ) : List Flag :=
  (List.range d).map (atIndex (full b v p))

def matrix (d : ℕ) (b : Base) : Matrix :=
  (optionList b.2.length).map fun p => (List.range b.2.length).map (padded d b p)

def preprocess (d : ℕ) (q : Query) : Raw := (initial q, matrix d (initial q))

theorem keep_eq (a : Visit d) (w : Fin a.x.n) :
    keep (address a) w.val = decide (w ∈ alive a.x a.u a.v) := by
  have hr : row (data a.x) a.u.val = (nblOf a.x a.u).map Fin.val := row_eq a.x a.u
  rw [Bool.eq_iff_iff]
  simp only [keep, address, hr, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, mem_vals, nblOf_mem, alive_mem]
  exact and_congr (decide_eq_true_iff (p := a.u.val < w.val))
    (or_congr (decide_eq_true_iff (p := a.v.val ≤ w.val)) Iff.rfl)

theorem initial_eq (a : Visit d) : initial (address a) = base (problem a) := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change (List.range a.x.n).filter (keep (address a)) =
      (ordered (alive a.x a.u a.v)).map Fin.val
    rw [← finRange_eq, List.filter_map]
    exact congrArg (fun f => ((List.finRange a.x.n).filter f).map Fin.val)
      (funext (keep_eq a))
  · exact tab_eq (row (data a.x)) (fun v => (nbr (problem a) v).map Fin.val) (row_eq a.x)

theorem allNbr_eq (P : DirectedProblem (Fin n) d) (v : Fin n) :
    allNbr (base P) v.val = (nbr P v).map Fin.val :=
  tab_read (fun u => (nbr P u).map Fin.val) v []

theorem full_eq (P : DirectedProblem (Fin n) d) (v : Fin n) (p : Option (Fin n)) :
    full (base P) v.val (flag p) = (slotList (nbr P) P.S v p).map Fin.val := by
  rw [full, allNbr_eq]
  cases p with
  | none =>
    change ((nbr P v).map Fin.val).filter (fun w => decide (w ∈ (ordered P.S).map Fin.val)) =
      ((nbr P v).filter (fun u => decide (u ∈ P.S))).map Fin.val
    rw [List.filter_map]
    have h : (fun w => decide (w ∈ (ordered P.S).map Fin.val)) ∘ Fin.val =
        (fun u : Fin n => decide (u ∈ P.S)) := by
      funext u
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, decide_eq_true_eq, mem_ordered]
    rw [h]
  | some u =>
    have hn : (nbr P v).Nodup := (List.nodup_finRange n).filter _
    change ((nbr P v).map Fin.val).filter (fun w => decide (w ≠ u.val)) =
      ((nbr P v).erase u).map Fin.val
    rw [List.filter_map, hn.erase_eq_filter]
    have h : (fun w => decide (w ≠ u.val)) ∘ Fin.val =
        (fun w : Fin n => w != u) := by
      funext w
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply,decide_eq_true_eq,bne_iff_ne,Fin.val_ne_iff]
    rw [h]

theorem full_visit (a : Visit d) (v : Fin a.x.n) (p : Option (Fin a.x.n)) :
    full (initial (address a)) v.val (flag p) =
      (slotList (nblOf a.x) (alive a.x a.u a.v) v p).map Fin.val := by
  rw [initial_eq]
  exact full_eq (problem a) v p

theorem atIndex_eq (l : List (Fin n)) (i : ℕ) :
    atIndex (l.map Fin.val) i = flag (l[i]?) := by
  rw [atIndex,List.length_map,List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases hi : i < l.length
  · rw [List.getElem?_eq_getElem hi, decide_eq_true hi] <;> rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), decide_eq_false hi] <;> rfl

theorem padded_eq (a : Visit d) (v : Fin a.x.n) (p : Option (Fin a.x.n)) :
    padded d (base (problem a)) (flag p) v.val = vector (problem a) v p := by
  rw [padded, full_eq]
  let l := slotList (nblOf a.x) (alive a.x a.u a.v) v p
  exact tab_eq (atIndex (l.map Fin.val)) (fun j => flag ((problem a).slots v p j))
    (fun j => atIndex_eq l j.val)

theorem optionList_eq (n : ℕ) : optionList n = (options n).map flag := by
  rw [optionList, options, List.map_cons, List.map_map, ← finRange_eq, List.map_map] <;> rfl

theorem base_size (P : DirectedProblem (Fin n) d) : (base P).2.length = n := by
  simp [base,tab]

theorem preprocess_eq (a : Visit d) :
    preprocess d (address a) = pack (problem a) := by
  rw [preprocess, initial_eq, pack, matrix, base_size, optionList_eq, List.map_map]
  refine Prod.ext rfl ?_
  dsimp only
  apply List.map_congr_left
  intro p _
  exact tab_eq (padded d (base (problem a)) (flag p)) (fun v => vector (problem a) v p)
    (fun v => padded_eq a v p)

/-! Polynomial machines are total on all raw inputs. -/

section Poly
variable {A : Type} {e : A ↪ List Bool} {b : A → Base} {v j : A → ℕ} {p : A → Flag}

theorem initialPoly : ComputableInPolyTime initial encQuery encBase := by
  have hq : ComputableInPolyTime (fun q : Query => q) encQuery encQuery :=
    ComputableInPolyTime.id'
  have hx := ComputableInPolyTime.fst encQuery encUnary
  have hw := ComputableInPolyTime.snd encQuery encUnary
  have hr := rowPoly.comp hx.fst'
  have hk : ComputableInPolyTime (fun z : Query × ℕ => keep z.1 z.2)
      (encProd encQuery encUnary) encBool :=
    bool_and' (unary_lt' hx.fst'.snd' hw)
      (bool_or' (unary_le' hx.snd' hw) (bool_not.comp (decide_mem hr hw)))
  exact (hq.snd'.prod
    (filterWithInput (test := keep) (unary_range' hq.fst'.fst'.fst') hk)).prod
      (rowsPoly.comp hq.fst'.fst')

theorem allNbrPoly (hb : ComputableInPolyTime b e encBase)
    (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun x => allNbr (b x) (v x)) e encVertices :=
  listGetDWithInput hb.snd' hv []

theorem fullPoly (hb : ComputableInPolyTime b e encBase)
    (hv : ComputableInPolyTime v e encUnary) (hp : ComputableInPolyTime p e encFlag) :
    ComputableInPolyTime (fun x => full (b x) (v x) (p x)) e encVertices := by
  have hl := allNbrPoly hb hv
  have hx := ComputableInPolyTime.fst e encUnary
  have hw := ComputableInPolyTime.snd e encUnary
  exact ComputableInPolyTime.ite hp.fst'
    (filterWithInput (test := fun x w => decide (w ≠ (p x).2)) hl
      (decide_ne hw (hp.snd'.comp hx)))
    (filterWithInput (test := fun x w => decide (w ∈ (b x).1.2)) hl
      (decide_mem (hb.fst'.snd'.comp hx) hw))

theorem atIndexPoly {l : A → List ℕ} (hl : ComputableInPolyTime l e encVertices)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => atIndex (l x) (j x)) e encFlag :=
  (unary_lt' hj (length_list' hl)).prod (listGetDWithInput hl hj 0)

theorem optionListPoly (hn : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun x => optionList (v x)) e (encList encFlag) := by
  have ht : ComputableInPolyTime (fun _ : A × ℕ => true) (encProd e encUnary) encBool :=
    const true
  exact cons' (const (false,0)) (listTabulate (g := fun _ i => (true,i)) hn
    (ht.prod (ComputableInPolyTime.snd e encUnary)))

theorem paddedPoly (d : ℕ) (hb : ComputableInPolyTime b e encBase)
    (hp : ComputableInPolyTime p e encFlag) (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun x => padded d (b x) (p x) (v x)) e (encList encFlag) :=
  mapConst (List.range d) (f := fun x => atIndex (full (b x) (v x) (p x)))
    (fun j _ => atIndexPoly (fullPoly hb hv hp) (const j))

theorem matrixPoly (d : ℕ) : ComputableInPolyTime (matrix d) encBase encMatrix := by
  have hb : ComputableInPolyTime (fun b : Base => b) encBase encBase :=
    ComputableInPolyTime.id'
  have hx := ComputableInPolyTime.fst encBase encFlag
  have hy := ComputableInPolyTime.fst (encProd encBase encFlag) encUnary
  have hv := ComputableInPolyTime.snd (encProd encBase encFlag) encUnary
  exact mapWithInput
    (f := fun (b : Base) p => (List.range b.2.length).map (padded d b p))
    (optionListPoly (length_list' hb.snd'))
    (listTabulate (g := fun z : Base × Flag => padded d z.1 z.2)
      (length_list' hx.snd') (paddedPoly d hy.fst' hy.snd' hv))

theorem preprocessPoly (d : ℕ) :
    ComputableInPolyTime (preprocess d) encQuery encRaw :=
  initialPoly.prod ((matrixPoly d).comp initialPoly)

end Poly

theorem problemRealize (d : ℕ) :
    Realize encQuery (address (d := d)) encRaw (fun a => pack (problem a)) :=
  ⟨_,preprocessPoly d,preprocess_eq⟩

#print axioms full_visit
#print axioms preprocess_eq
#print axioms preprocessPoly
#print axioms problemRealize

end FPTASBoth.HardInput.Problem

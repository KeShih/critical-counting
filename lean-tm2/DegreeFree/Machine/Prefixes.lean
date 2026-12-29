import DegreeFree.Machine.Avoid

/-! Encode signed lists with unary labels. For each item, record all
labels to its left. Only membership is queried, so repetitions are safe. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Uniform

abbrev Signed := Port × Bool
abbrev Term := ℚ × SList Port
abbrev encSigned : Signed ↪ List Bool := encProd encPort encBool
abbrev encSL := encList encSigned
abbrev encTerm : Term ↪ List Bool := encProd encRat encSL
abbrev encMix := encList encTerm

def packList {m : ℕ} (l : SList (Slot (Fin m))) : SList Port := l.map fun p => (port p.1,p.2)
def packMix {m : ℕ} (u : Mix (Slot (Fin m))) : Mix Port := u.map fun p => (p.1,packList p.2)

abbrev Record := Port × Bool × List ℕ
abbrev encRecord := encProd encPort (encProd encBool (encList encUnary))

def pad : Signed := ((0,false),false)
def record (s : List ℕ) (l : SList Port) (i : ℕ) : Record :=
  let p := l.getD i pad
  (p.1,p.2,s ++ ((l.take i).map fun a => a.1.1))

def records (s : List ℕ) (l : SList Port) := (List.range l.length).map (record s l)

theorem records_cons (s : List ℕ) (p : Signed) (l : SList Port) :
    records s (p :: l) = (p.1,p.2,s) :: records (s ++ [p.1.1]) l := by
  simp only [records,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  · simp [record,List.getD_eq_getElem?_getD]
  · apply List.map_congr_left
    intro i _
    simp [record,List.getD_eq_getElem?_getD,List.take_succ_cons]

theorem records_poly : ComputableInPolyTime (records []) encSL (encList encRecord) := by
  have hl := ComputableInPolyTime.fst encSL encUnary
  have hi := ComputableInPolyTime.snd encSL encUnary
  have hv := listGetDWithInput hl hi pad
  have ht := listTakeWithInput hl hi
  have hs := (ComputableInPolyTime.map (ComputableInPolyTime.fst encPort encBool).fst').comp ht
  refine listTabulate (g := record []) (length_list encSigned) ?_
  exact (hv.fst'.prod (hv.snd'.prod hs)).of_enc_eq fun p => by simp [record]

variable (x : Input)

theorem avoid_nil : avoidSet x [] = ∅ := by ext; simp [avoidSet]

theorem avoid_insert (l : List ℕ) (e : Ix x) :
    avoidSet x (e.val :: l) = insert e (avoidSet x l) := by
  ext i
  simp [avoidSet,Fin.ext_iff]

theorem avoid_append (s t : List ℕ) :
    avoidSet x (s ++ t) = avoidSet x s ∪ avoidSet x t := by
  ext i
  simp [avoidSet]

abbrev ActualRec := Point x × Bool × Finset (Ix x)

def agrees (p : Record) (t : ActualRec x) :=
  p.1 = port t.1 ∧ p.2.1 = t.2.1 ∧ avoidSet x p.2.2 = t.2.2

theorem records_sum (f : Record → ℚ) (g : ActualRec x → ℚ)
    (he : ∀ p t, agrees x p t → f p = g t)
    (l : SList (Point x)) {s : List ℕ} {S : Finset (Ix x)} (hs : avoidSet x s = S) :
    ((records s (packList l)).map f).sum = ((terms (network (Ix x)) S l).map g).sum := by
  induction l generalizing s S with
  | nil => simp [records,terms,packList]
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    have h : packList ((a,b) :: l) = (port a,b) :: packList l := rfl
    rw [h,records_cons,terms,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    refine congrArg₂ (· + ·) (he _ _ ⟨rfl,rfl,hs⟩) (ih ?_)
    rw [avoid_append,hs]
    ext i
    simp [network,port,avoidSet,Fin.ext_iff,or_comm]

#print axioms records_poly
end FPTASBoth.Ising.Uniform

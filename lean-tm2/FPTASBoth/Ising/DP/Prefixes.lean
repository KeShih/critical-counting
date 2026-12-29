import FPTASBoth.Ising.DP.Setup

/-! A signed item remembers the heads of the strictly earlier items.
Keeping duplicates is harmless for the membership test. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.DP

abbrev Record := Dart × Bool × List Port
abbrev encRecord := encProd encDart (encProd encBool (encList encPort))
def pad : Signed := (((false,(0,0)),false),false)

def record (r : Run) (l : SList Dart) (s : List Port) (i : ℕ) : Record :=
  let p := l.getD i pad
  (p.1,p.2,s ++ ((l.take i).map fun a => headAt r a.1))

def records (r : Run) (s : List Port) (l : SList Dart) : List Record :=
  (List.range l.length).map (record r l s)

theorem records_cons (r : Run) (s : List Port) (p : Signed) (l : SList Dart) :
    records r s (p :: l) =
      (p.1,p.2,s) :: records r (s ++ [headAt r p.1]) l := by
  simp only [records,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  · simp [record,List.getD_eq_getElem?_getD]
  · apply List.map_congr_left
    intro i _
    simp [record,List.getD_eq_getElem?_getD,List.take_succ_cons]

theorem records_poly :
    ComputableInPolyTime (fun p : Run × SList Dart => records p.1 [] p.2)
      (encProd encRun (encList encSigned)) (encList encRecord) := by
  have hl := ComputableInPolyTime.snd encRun (encList encSigned)
  have h := ComputableInPolyTime.fst (encProd encRun (encList encSigned)) encUnary
  have hi := ComputableInPolyTime.snd (encProd encRun (encList encSigned)) encUnary
  have hv := listGetDWithInput h.snd' hi pad
  have ht := listTakeWithInput h.snd' hi
  have hu := ComputableInPolyTime.fst (encProd (encProd encRun (encList encSigned)) encUnary) encSigned
  have hp := ComputableInPolyTime.snd (encProd (encProd encRun (encList encSigned)) encUnary) encSigned
  have hs := mapWithInput (f := fun x p => headAt x.1.1 p.1) ht (head_poly hu.fst'.fst' hp.fst')
  refine listTabulate (g := fun x : Run × SList Dart => record x.1 x.2 [])
    (encB := encRecord) (length_list' hl) ?_
  have hr := hv.fst'.prod (hv.snd'.prod hs)
  refine hr.of_enc_eq fun p => congrArg encRecord ?_
  simp only [record, List.nil_append] <;> rfl

variable {Δ : ℕ} (j : Job Δ)

def covers (s : List Port) (S : Finset (ActualPort j)) : Prop :=
  ∀ v : ActualPort j, packPort v ∈ s ↔ v ∈ S

theorem covers_nil : covers j [] ∅ := by intro v; simp

theorem covers_union {s t : List Port} {S T : Finset (ActualPort j)}
    (hs : covers j s S) (ht : covers j t T) : covers j (s ++ t) (S ∪ T) := by
  intro v
  rw [List.mem_append,Finset.mem_union,hs v,ht v]

theorem covers_push {s : List Port} {S : Finset (ActualPort j)} (hs : covers j s S)
    (v : ActualPort j) : covers j (packPort v :: s) (insert v S) := by
  intro w
  rw [List.mem_cons, Finset.mem_insert, packPort_eq, hs w]

abbrev ActualRec := Actual j × Bool × Finset (ActualPort j)

def agrees (p : Record) (t : ActualRec j) : Prop :=
  p.1 = packDart t.1 ∧ p.2.1 = t.2.1 ∧ covers j p.2.2 t.2.2

theorem records_sum (f : Record → ℚ) (g : ActualRec j → ℚ)
    (he : ∀ p t, agrees j p t → f p = g t)
    (l : SList (Actual j)) {s : List Port} {S : Finset (ActualPort j)} (hs : covers j s S) :
    ((records (runAt j.val.1 (key j)) s (packList l)).map f).sum =
      ((terms (actualNet j) S l).map g).sum := by
  induction l generalizing s S with
  | nil => simp [records,terms,packList]
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    have h : packList ((a,b) :: l) = (packDart a,b) :: packList l := rfl
    rw [h,records_cons,terms,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    refine congrArg₂ (· + ·) (he _ _ ⟨rfl,rfl,hs⟩) (ih ?_)
    intro v
    simp only [List.mem_append,List.mem_singleton,head_eq,packPort_eq,hs v,
      Finset.mem_insert,actualNet]
    exact or_comm

#print axioms records_poly
#print axioms records_sum
end FPTASBoth.Ising.DP

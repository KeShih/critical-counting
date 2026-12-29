import Ising64.Weights

/-! Linear list operations. The flat map copies each emitted spine
once. Retaining the first occurrence of each label uses the explicit
list of earlier labels. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture
open CriticalCounting.Walks.Cost

variable {A B E : Type} {n m c : ℕ}

def flatM (f : A → TimeM (List B)) : List A → TimeM (List B)
  | [] => TimeM.charge [] 1
  | x::xs => do
    let u ← f x
    let v ← flatM f xs
    TimeM.charge (u++v) (u.length+3)

@[simp] theorem flatM_val (f : A → TimeM (List B)) (l : List A) :
    (flatM f l).val = l.flatMap (fun x => (f x).val) := by
  induction l <;> simp [flatM, *]

def flatCost (n m c : ℕ) := n*(c+(m+3))+1

theorem flatM_time {f : A → TimeM (List B)} {l : List A} (hn : l.length ≤ n)
    (h : ∀ x ∈ l, (f x).time ≤ c ∧ (f x).val.length ≤ m) :
    (flatM f l).time ≤ flatCost n m c := by
  refine le_trans (b := flatCost l.length m c) ?_
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)
  clear hn
  induction l with
  | nil => simp [flatM,flatCost]
  | cons x l ih =>
    obtain ⟨hc,hm⟩ := h x List.mem_cons_self
    have hu := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    rw [flatM,time_bind,time_bind,time_charge,List.length_cons]
    unfold flatCost at hu ⊢
    rw [Nat.succ_mul]
    omega

def putM (a : A) (b : Bool) (m : Mix A) : TimeM (Mix A) :=
  mapL (fun p => TimeM.charge (p.1,(a,b)::p.2) 4) m

@[simp] theorem putM_val (a : A) (b : Bool) (m : Mix A) :
    (putM a b m).val = put a b m := by simp [putM,put]

def putCost (n : ℕ) := n*(4+1)+1

theorem putM_time {a : A} {b : Bool} {x : Mix A} (hn : x.length ≤ n) :
    (putM a b x).time ≤ putCost n :=
  (map_time (u := 4) (fun _ _ => le_rfl)).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ hn) _)

variable [DecidableEq E]

def retainM (seen : List E) : SList (Slot E) → TimeM (SList (Slot E))
  | [] => TimeM.charge [] 1
  | (a,σ)::l => do
    let b ← TimeM.charge (decide (a.1 ∈ seen)) (2*seen.length+3)
    if b then retainM seen l
    else
      let r ← retainM (a.1::seen) l
      TimeM.charge ((a,σ)::r) 3

@[simp] theorem retainM_val (seen : List E) (l : SList (Slot E)) :
    (retainM seen l).val = retainAux (network E) seen l := by
  induction l generalizing seen with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,σ⟩ := p
    simp only [retainM,val_bind,val_charge,decide_eq_true_eq,retainAux,network]
    by_cases h : a.1 ∈ seen <;> simp [ih,network,h]

def retainCost (n : ℕ) := n*(2*n+6)+1

theorem retainM_time (seen : List E) (l : SList (Slot E)) (h : seen.length+l.length ≤ n) :
    (retainM seen l).time ≤ l.length*(2*n+6)+1 := by
  induction l generalizing seen with
  | nil => simp [retainM]
  | cons p l ih =>
    obtain ⟨a,σ⟩ := p
    rw [List.length_cons] at h
    rw [retainM,time_bind,time_charge,List.length_cons,Nat.succ_mul l.length]
    split
    · have ht := ih seen (by omega)
      omega
    · rw [time_bind,time_charge]
      have ht := ih (a.1::seen) (by rw [List.length_cons]; omega)
      omega

def trimM (x : Mix (Slot E)) : TimeM (Mix (Slot E)) :=
  mapL (fun p => do
    let l ← retainM [] p.2
    TimeM.charge (p.1,l) 2) x

@[simp] theorem trimM_val (x : Mix (Slot E)) :
    (trimM x).val = trim (network E) x := by simp [trimM,trim,retain]

def trimCost (m n : ℕ) := m*((retainCost n+2)+1)+1

theorem trimM_time {x : Mix (Slot E)} (hm : x.length ≤ m) (hs : Short n x) :
    (trimM x).time ≤ trimCost m n := by
  unfold trimM
  refine (map_time (u := retainCost n + 2) ?_).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _)
  intro p hp
  have hz := hs p hp
  have h := retainM_time [] p.2 (by simpa using hz : ([] : List E).length+p.2.length ≤ n)
  exact Nat.add_le_add_right (h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hz) _)) _

#print axioms flatM_time
#print axioms trimM_time
end CriticalCounting.Threshold.Spin.Fast.Meter

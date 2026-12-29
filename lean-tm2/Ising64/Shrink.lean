import Ising64.Herd
import Ising64.MergeGrid

/-! Populate the two arrays for one call of the greedy procedure.
Each ordered pair incurs one evaluation of the kernel. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

variable {A : Type} {n N M D z c : ℕ}

abbrev Engine (A : Type) := SList A → SList A → TimeM ℚ

def matrix (g : Engine A) : Gram A := fun x y => (g x y).val

def Tame (g : Engine A) (n z c : ℕ) : Prop :=
  ∃ E F : ℕ, 0 < E ∧ E.size ≤ z ∧ F.size ≤ z ∧
  ∀ x y, x.length ≤ n → y.length ≤ n →
    Wit (g x y).val E F ∧ (g x y).time ≤ c

def shrinkM (g : Engine A) (M : ℕ) (m : Mix A) : TimeM (Mix A) := do
  let a ← pack m
  let w ← tab fun i => TimeM.charge (a i).1 2
  let K ← tab fun i => tab fun j => do
    let p ← TimeM.charge ((a i).2, (a j).2) 4
    g p.1 p.2
  let l ← greedy M w K
  let b ← divQ 1 (M : ℚ)
  mapL (fun i => TimeM.charge (b,(a i).2) 4) l

@[simp] theorem shrinkM_val (g : Engine A) (M : ℕ) (m : Mix A) :
    (shrinkM g M m).val = shrink (matrix g) M m := by
  simp only [shrinkM,val_bind,pack_val,tab_val,val_charge,greedy_val,
    divQ_val,one_div,mapL_val,shrink,matrix]
  rfl

def shrinkCost (N M z c : ℕ) :=
  2*N+1 + (tabCost N 2 + (tabCost N (tabCost N (4+c)) +
    (greedyCost N M z + (scalar z + (M*(4+1)+1)))))

theorem shrinkM_time {g : Engine A} {m : Mix A}
    (ht : Tame g n z c) (hl : m.length ≤ N) (hs : Short n m)
    (h : Slice D m) (hn : N.size ≤ z) (hd : D.size ≤ z) (hm : M.size ≤ z) :
    (shrinkM g M m).time ≤ shrinkCost N M z c := by
  obtain ⟨E,F,he,hE,hF,hg⟩ := ht
  let a := (pack m).val
  have ha (i : Fin m.length) : a i ∈ m := by
    simp only [a,pack_val]
    exact List.getElem_mem _
  have hk (i j : Fin m.length) :=
    hg _ _ (hs _ (ha i)) (hs _ (ha j))
  have p : GramLimits m.length N D D E F z := ⟨hl,hn,h.den,he,hd,hd,hE,hF⟩
  have hgr := greedy_time (w := fun i => (a i).1)
    (K := fun i j => matrix g (a i).2 (a j).2) p hm
    (fun i => h.entry _ (ha i)) (fun i j => (hk i j).1)
  simp only [shrinkM,time_bind,pack_time,tab_val,val_charge,greedy_val,divQ_time,shrinkCost]
  refine Nat.add_le_add (by omega) (Nat.add_le_add (tab_fin hl (fun _ => le_rfl))
    (Nat.add_le_add (tab_fin hl (fun i => tab_fin hl (fun j =>
      Nat.add_le_add le_rfl (hk i j).2))) (Nat.add_le_add hgr (Nat.add_le_add ?_ ?_))))
  · exact arithmetic (by rw [sizeQ_one]; omega) (by rw [sizeQ_natCast]; omega)
  · exact (map_time (u := 4) (fun _ _ => le_rfl)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (herd_length_le _ _ _)) _)

#print axioms shrinkM_val
#print axioms shrinkM_time
end CriticalCounting.Threshold.Spin.Fast.Meter

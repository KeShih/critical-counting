import FPTASBoth.CIT.Data
import FPTASBoth.CIT.Avoid
import FPTASBoth.GreedyBoth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import Mathlib.Data.List.Count

/-! Conditional weights and Gram tables for one engine pool. The order is
inherited from the input pool. Even when several slots store equal triples,
they remain distinct indices in the greedy computation. -/
open CritFPTAS CritFPTAS.CITN
open CriticalCounting.Walks
namespace FPTASBoth.HardInput.CIT

namespace Pool

def total (l : List Choice) : ℚ := (l.map fun a => a.2.2).sum

def read (l : List Choice) (i : ℕ) : Choice := l.getD i ([],0,0)

def gram (d : ℕ) (m : Model) (s : State) (r : ℕ) (a b : Choice) : ℚ :=
  a.2.1 * b.2.1 * avoid d m s (a.1 ++ b.1) r

def prepare (d : ℕ) (m : Model) (r : ℕ) (s : State) (l : List Choice) : Greedy.Input :=
  (l.length, (List.range l.length).map (fun i => (read l i).2.2 / total l),
    (List.range l.length).map fun i =>
      (List.range l.length).map fun j => gram d m s r (read l i) (read l j))

def emit (M : ℕ) (s : State) (l : List Choice) (idx : List ℕ) (i : ℕ) : Record :=
  (s,(read l i).1,(read l i).2.1,(idx.count i : ℚ) * total l / M)

/-- Output only the chosen indices, once per slot, with the greedy
multiplicity in its mass. The scan goes in increasing original index. -/
def collect (M : ℕ) (s : State) (l : List Choice) (idx : List ℕ) : List Record :=
  ((List.range l.length).filter fun i => decide (i ∈ idx)).map (emit M s l idx)

variable {n d J K : ℕ}

theorem read_eq (l : List (EngA.Cand (Fin n))) (a : EngA.Cand (Fin n))
    (i : Fin l.length) :
    read (l.map choice) i.val = choice (l.getD i.val a) := by
  simp [read,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem i.isLt]

theorem total_eq (l : List (EngA.Cand (Fin n))) :
    total (l.map choice) = (l.map EngA.Cand.m).sum := by
  rw [total,List.map_map] <;> rfl

theorem gram_eq (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d)
    (k h : ℕ) (fin : CSt (Fin n) c.J k → ℚ)
    (u : CSt (Fin n) c.J k) (r : ℕ) (a b : EngA.Cand (Fin n)) :
    gram d (model P c k) (state u) r (choice a) (choice b) =
      EngA.gramE (cInst P c k h fin) u r a b := by
  unfold EngA.gramE
  rw [← avoid_eq P c k h fin u (a.E ++ b.E) r,List.map_append] <;> rfl

def lookup {w : ℕ} (g : Fin w → Fin w → ℚ) (i j : Fin w) : ℚ :=
  ((Array.ofFn fun a => Array.ofFn fun b => g a b).getD i.val #[]).getD j.val 0

theorem lookup_eq {w : ℕ} (g : Fin w → Fin w → ℚ) : lookup g = g := by
  funext i j
  simp [lookup]

theorem prepare_eq (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d)
    (k h : ℕ) (fin : CSt (Fin n) c.J k → ℚ) (r : ℕ) (u : CSt (Fin n) c.J k)
    (l : List (EngA.Cand (Fin n))) (a : EngA.Cand (Fin n)) :
    prepare d (model P c k) r (state u) (l.map choice) =
      Greedy.input
        (fun i : Fin l.length => (l.getD i.val a).m / (l.map EngA.Cand.m).sum)
        (lookup fun i j => EngA.gramE (cInst P c k h fin) u r
          (l.getD i.val a) (l.getD j.val a)) := by
  simp only [prepare,List.length_map,total_eq,Greedy.range_ofFn,read_eq l a,
    gram_eq P c k h fin,lookup_eq,Greedy.input,Greedy.vector,Greedy.matrix] <;> rfl

theorem keep_eq {w : ℕ} (idx : List (Fin w)) :
    ((List.range w).filter fun i => decide (i ∈ idx.map Fin.val)) =
      ((List.finRange w).filter fun i => decide (i ∈ idx)).map Fin.val := by
  have he : (List.finRange w).map Fin.val = List.range w := by
    apply List.ext_getElem
    · simp
    · intros; simp
  rw [← he,List.filter_map]
  simp only [Function.comp_def,List.mem_map_of_injective Fin.val_injective]

theorem collect_eq (M : ℕ) (u : CSt (Fin n) J K) (l : List (EngA.Cand (Fin n)))
    (a : EngA.Cand (Fin n)) (idx : List (Fin l.length)) :
    collect M (state u) (l.map choice) (idx.map Fin.val) =
      (((List.finRange l.length).filter fun i => decide (i ∈ idx)).map fun i =>
        (⟨u,(l.getD i.val a).E,(l.getD i.val a).w,
          (idx.count i : ℚ) * (l.map EngA.Cand.m).sum / M⟩ :
            EngA.Rec (CSt (Fin n) J K) (Fin n))).map record := by
  rw [collect,List.length_map,keep_eq,List.map_map,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def,emit,read_eq l a,total_eq,
    List.count_map_of_injective idx Fin.val Fin.val_injective] <;> rfl

end Pool

def pool (d : ℕ) (m : Model) (M r : ℕ) (s : State) (l : List Choice) : List Record :=
  Pool.collect M s l (Greedy.solve (Pool.prepare d m r s l) M)

theorem pool_eq {n d : ℕ} (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d)
    (k h : ℕ) (fin : CSt (Fin n) c.J k → ℚ) (M r : ℕ) (u : CSt (Fin n) c.J k)
    (l : List (EngA.Cand (Fin n))) :
    pool d (model P c k) M r (state u) (l.map choice) =
      (EngA.herdPool (cInst P c k h fin) M r u l).map record := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [pool,Pool.prepare_eq P c k h fin r u (a :: l) a,Greedy.solve_eq]
    exact Pool.collect_eq M u (a :: l) a _

#print axioms pool_eq
end FPTASBoth.HardInput.CIT

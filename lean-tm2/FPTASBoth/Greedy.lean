import CriticalCounting.Walks.Average
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Fin

/-! Shared greedy selection. The changing state is a reverse list of indices.
A fresh sum over this list gives each current score exactly. This makes the
state size independent of the rational coefficients and the score denominators. -/

open CriticalCounting.Walks
namespace FPTASBoth.Greedy

abbrev Vec := List ℚ
abbrev Mat := List Vec
abbrev Net := ℕ × Mat
abbrev Input := ℕ × Vec × Mat
abbrev History := List ℕ

def at2 (K : Mat) (i j : ℕ) : ℚ := (K.getD i []).getD j 0

def total (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum

def centered (x : Input) (i j : ℕ) : ℚ :=
  let w := fun k => x.2.1.getD k 0
  let K := at2 x.2.2
  K i j - total x.1 (fun l => w l * K i l) - total x.1 (fun l => w l * K l j) +
    total x.1 (fun l => total x.1 (fun k => w l * w k * K l k))

def net (x : Input) : Net :=
  (x.1, (List.range x.1).map fun i => (List.range x.1).map (centered x i))

def score (p : Net × History) (j : ℕ) : ℚ :=
  at2 p.1.2 j j + (p.2.map fun i => 2 * at2 p.1.2 i j).sum

def update (p : Net × History) (b i : ℕ) : ℕ :=
  if decide (score p i < score p b) then i else b

def pick (p : Net × History) : ℕ := (List.range p.1.1).foldl (update p) 0

def step (N : Net) (h : History) := pick (N,h) :: h

def run (N : Net) (m : ℕ) : History :=
  if decide (0 < N.1) then ((step N)^[m] []).reverse else []

def solve (x : Input) (m : ℕ) := run (net x) m

theorem pick_le (p : Net × History) : pick p ≤ p.1.1 := by
  have aux (l : List ℕ) (hl : ∀ i ∈ l, i < p.1.1) (b : ℕ) (hb : b ≤ p.1.1) :
      l.foldl (update p) b ≤ p.1.1 := by
    induction l generalizing b with
    | nil => exact hb
    | cons i l ih =>
      rw [List.foldl_cons]
      refine ih (fun j h => hl j (List.mem_cons_of_mem _ h)) _ ?_
      unfold update
      split
      · exact (hl i (List.mem_cons_self ..)).le
      · exact hb
  exact aux _ (fun _ hi => List.mem_range.mp hi) _ (Nat.zero_le _)

variable {s : ℕ}

def vector (f : Fin s → ℚ) := List.ofFn f
def matrix (G : Fin s → Fin s → ℚ) := List.ofFn (fun i => vector (G i))

def input (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) : Input := (s,vector w,matrix K)

theorem vector_eq (f : Fin s → ℚ) (j : Fin s) : (vector f).getD j.val 0 = f j := by
  unfold vector
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem matrix_eq (G : Fin s → Fin s → ℚ) (i j : Fin s) :
    at2 (matrix G) i.val j.val = G i j := by
  unfold at2 matrix
  rw [List.getD_eq_getElem (List.ofFn fun k => vector (G k)) [] (n := i.val) (by simp),List.getElem_ofFn]
  exact vector_eq (G i) j

theorem range_ofFn {B : Type} (f : ℕ → B) (s : ℕ) :
    (List.range s).map f = List.ofFn (fun i : Fin s => f i.val) := by
  apply List.ext_getElem
  · simp
  · intros; simp

theorem total_eq (s : ℕ) (f : ℕ → ℚ) : total s f = ∑ i : Fin s, f i.val := by
  rw [total,range_ofFn,Fin.sum_ofFn]

theorem centered_eq (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) (i j : Fin s) :
    centered (input w K) i.val j.val = cgram w K i j := by
  simp only [centered,input,total_eq,vector_eq,matrix_eq,cgram]

theorem net_eq (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) :
    net (input w K) = (s,matrix (cgram w K)) := by
  change (s, (List.range s).map fun i => (List.range s).map (centered (input w K) i)) = _
  simp only [range_ofFn,centered_eq,matrix,vector]

theorem pick_eq (p : Net × History) (n : p.1.1 = s) (hs : 0 < s)
    (f : Fin s → ℚ) (h : ∀ j : Fin s, score p j.val = f j) :
    pick p = (argminFrom f ⟨0,hs⟩).val := by
  have aux (l : List (Fin s)) (b : Fin s) :
      (l.map Fin.val).foldl (update p) b.val =
        (l.foldl (fun best i => if f i < f best then i else best) b).val := by
    induction l generalizing b with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.foldl_cons,List.foldl_cons,← ih]
      simp only [update,h,decide_eq_true_eq]
      split <;> rfl
  have he : (List.finRange s).map Fin.val = List.range s := by
    apply List.ext_getElem
    · simp
    · intros; simp
  rw [pick,n,← he]
  exact aux _ ⟨0,hs⟩

theorem iterate_eq (G : Fin s → Fin s → ℚ) (hs : 0 < s) (m : ℕ)
    (h : History) (f : Fin s → ℚ)
    (hf : ∀ j : Fin s, score ((s,matrix G),h) j.val = f j) :
    ((step (s,matrix G))^[m] h).reverse =
      h.reverse ++ (herdAux G ⟨0,hs⟩ m f).map Fin.val := by
  induction m generalizing h f with
  | zero => simp [herdAux]
  | succ m ih =>
    let i := argminFrom f ⟨0,hs⟩
    have hp : pick ((s,matrix G),h) = i.val := pick_eq ((s,matrix G),h) rfl hs f hf
    have hu (j : Fin s) : score ((s,matrix G),i.val :: h) j.val = f j + 2 * G i j := by
      rw [← hf j]
      simp only [score,List.map_cons,List.sum_cons,matrix_eq]
      ac_rfl
    rw [Function.iterate_succ_apply,step,hp,ih (i.val :: h) (fun j => f j + 2 * G i j) hu]
    simp [herdAux,i]

theorem run_eq (G : Fin s → Fin s → ℚ) (hs : 0 < s) (m : ℕ) :
    run (s,matrix G) m = (herdAux G ⟨0,hs⟩ m (fun j => G j j)).map Fin.val := by
  have h (j : Fin s) : score ((s,matrix G),[]) j.val = G j j := by simp [score,matrix_eq]
  simpa [run,hs] using iterate_eq G hs m [] (fun j => G j j) h

theorem solve_eq (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) (m : ℕ) :
    solve (input w K) m = (herd m w K).map Fin.val := by
  rw [solve,net_eq,herd]
  split
  · rename_i h
    exact run_eq _ h m
  · rename_i h
    simp [run,h]

#print axioms solve_eq
end FPTASBoth.Greedy

import CriticalCounting.Walks.Cost.IsingBaseGram
import Mathlib.Data.List.GetD

/-! A rational transition matrix and one exclusion bit per dart suffice.
All rows and the exclusion vector have the same dart order. The matrix
need not be stochastic for the program or for its running-time bound. -/

open CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Avoid

abbrev Vec := List ℚ
abbrev Mat := List Vec
abbrev Flags := List Bool
abbrev Masked := Mat × Flags

def term (p : ℚ × Bool × ℚ) : ℚ := p.1 * (if p.2.1 then 0 else p.2.2)

def dot (r : Vec) (u : Flags) (v : Vec) : ℚ :=
  ((r.zip (u.zip v)).map term).sum

def step (p : Masked) (v : Vec) : Vec := p.1.map fun r => dot r p.2 v

def init (M : Mat) : Vec := M.map fun _ => 1

def table (p : Masked) (k : ℕ) : Vec := (step p)^[k] (init p.1)

theorem table_succ (p : Masked) (k : ℕ) :
    table p (k+1) = step p (table p k) := by
  simp only [table,Function.iterate_succ_apply']

theorem table_length (p : Masked) (k : ℕ) : (table p k).length = p.1.length := by
  cases k with
  | zero => simp [table,init]
  | succ k => rw [table_succ,step,List.length_map]

/-- The starting vertex is checked at depth one. The initial dart is
checked at depth two. At depth zero the answer is zero. -/
def mass (p : Masked) (root : Bool) (i h : ℕ) : ℚ :=
  if decide (h < 1) then 0
  else if root then 0
  else if decide (h < 2) then 1
  else if p.2.getD i false then 0
  else (table p (h-2)).getD i 0

variable {V D : Type} [DecidableEq V] [DecidableEq D]

def matOf (N : TurnNet V D ℚ) (ds : List D) : Mat :=
  ds.map fun a => ds.map (N.Q a)

def flagsOf (N : TurnNet V D ℚ) (ds : List D) (H : Finset V) : Flags :=
  ds.map fun b => decide (N.head b ∈ H)

def masked (N : TurnNet V D ℚ) (ds : List D) (H : Finset V) : Masked :=
  (matOf N ds,flagsOf N ds H)

private theorem zipped (ds : List D) (q : D → ℚ) (u : D → Bool) (f : D → ℚ) :
    (((ds.map q).zip ((ds.map u).zip (ds.map f))).map term) =
      ds.map (fun b => q b * (if u b then 0 else f b)) := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    exact congrArg (List.cons (q a * (if u a then 0 else f a))) ih

theorem read_map {B : Type} {ds : List D} {a : D} (ha : a ∈ ds) (f : D → B) (d : B) :
    (ds.map f).getD (ds.idxOf a) d = f a := by
  have hi := List.idxOf_lt_length_of_mem ha
  have hi' : ds.idxOf a < (ds.map f).length := by simpa only [List.length_map] using hi
  rw [List.getD_eq_getElem _ _ hi',List.getElem_map,List.getElem_idxOf hi]

variable [Fintype D] {ds : List D} (N : TurnNet V D ℚ)

theorem table_eq (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (H : Finset V) (k : ℕ) :
    table (masked N ds H) k = ds.map (avoidAux N H k) := by
  induction k with
  | zero =>
    change (ds.map (fun a => ds.map (N.Q a))).map (fun _ => (1 : ℚ)) = _
    rw [List.map_map] <;> exact List.map_congr_left (fun _ _ => rfl)
  | succ k ih =>
    rw [table_succ,ih,step]
    change (ds.map (fun a => ds.map (N.Q a))).map
      (fun row => dot row (flagsOf N ds H) (ds.map (avoidAux N H k))) = _
    rw [List.map_map]
    apply List.map_congr_left
    intro a _
    change dot (ds.map (N.Q a)) (flagsOf N ds H) (ds.map (avoidAux N H k)) =
      avoidAux N H (k+1) a
    rw [dot,flagsOf,zipped,avoidAux,sum_univ_eq_list_sum hnd hds]
    simp only [decide_eq_true_eq]

theorem table_mirror (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (H : Finset V) (k : ℕ) :
    table (masked N ds H) k = (avoidTab N H ds k).map Prod.snd := by
  rw [table_eq N hnd hds]
  cases k with
  | zero =>
    rw [avoidTab,List.map_map] <;> exact List.map_congr_left (fun _ _ => rfl)
  | succ k =>
    simp only [avoidTab,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro a _
    simp only [fetch_avoidTab N H hds,avoidAux]

theorem mass_eq (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D)
    (h : ℕ) (H : Finset V) :
    mass (masked N ds H) (decide (x ∈ H)) (ds.idxOf b₀) h =
      avoidMassDP N ds x b₀ h H := by
  rw [avoidMassDP_eq N hds]
  have hf : (masked N ds H).2.getD (ds.idxOf b₀) false = decide (N.head b₀ ∈ H) :=
    read_map (hds b₀) (fun b => decide (N.head b ∈ H)) false
  match h with
  | 0 => simp [mass,avoidMass]
  | 1 => simp [mass,avoidMass]
  | k+2 =>
    have hn : ¬k+2 < 1 := by omega
    have hn' : ¬k+2 < 2 := by omega
    simp only [mass,decide_eq_true_eq,hn,hn',if_false,hf,Nat.add_sub_cancel,
      table_eq N hnd hds,read_map (hds b₀),avoidMass]
    by_cases hx : x ∈ H <;> simp [hx]

theorem mass_cost_eq (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds)
    {o : NetOps V D} (ho : o.Computes N)
    {frozen : List V} {H : Finset V} (hH : ∀ v, v ∈ frozen ↔ v ∈ H)
    (x : V) (b₀ : D) (h : ℕ) :
    mass (masked N ds H) (decide (x ∈ H)) (ds.idxOf b₀) h =
      (avoidMassDPM o ds x b₀ h frozen).val := by
  rw [avoidMassDPM_val ho hH hnd hds,mass_eq N hnd hds]

#print axioms table_eq
#print axioms table_mirror
#print axioms mass_eq
#print axioms mass_cost_eq
end FPTASBoth.Ising.Avoid

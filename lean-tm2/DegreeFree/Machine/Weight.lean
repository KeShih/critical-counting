import DegreeFree.Machine.Splice
import FPTASBoth.Ising.Budget

/-! An intermediate iterate has only unit weights or reciprocal width.
A stored cell scales these weights once. This bound does not require
positivity of the input weights or validity of the endpoint data. -/

open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Mixture
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.Table CriticalCounting.Ising.Cost

namespace FPTASBoth.Ising.Uniform

def fresh (x : Input) := breadth x + 2
def price (d : ℕ) := 32 * (d+2)
def weightCap (x : Input) := price (block x) + fresh x

structure FitsMix (x : Input) (m : Measure x) (N Z : ℕ) : Prop where
  rows : m.length ≤ N
  bits : ∀ p ∈ m, sizeQ p.1 ≤ Z
  heads : ∀ p ∈ m, p.2.length ≤ x.2.1.length

theorem price_bounds {d : ℕ} (j : Fin d) :
    sizeQ (weightLeft j) ≤ price d ∧ sizeQ (1 - weightLeft j) ≤ price d := by
  have hd : sizeQ (d:ℚ) ≤ d + 1 := by rw [sizeQ_natCast]; exact Nat.add_le_add_right (size_le_self _) _
  have hj : sizeQ (j.val:ℚ) ≤ d + 1 := by
    rw [sizeQ_natCast]
    exact Nat.add_le_add_right ((size_le_self _).trans j.isLt.le) _
  have ha := sizeQ_sub_le (d:ℚ) (j.val:ℚ)
  have hb := sizeQ_sub_le ((d:ℚ) - j.val) 1
  have hc := sizeQ_div_le ((d:ℚ) - j.val - 1) ((d:ℚ) - j.val)
  have he := sizeQ_sub_le 1 (weightLeft j)
  unfold price weightLeft at *
  rw [sizeQ_one] at hb he
  omega

theorem blank_fit (x : Input) : FitsMix x blank (breadth x) (fresh x) := by
  refine ⟨breadth_pos x,?_,?_⟩
  · simp [blank,fresh]
  · simp [blank]

theorem trim_heads (x : Input) (m : Measure x) :
    ∀ p ∈ trim (network (Ix x)) m, p.2.length ≤ x.2.1.length := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  simpa only [Ix,Fintype.card_fin] using
    length_le_card_of_headsNodup (network (Ix x)) (headsNodup_retain _ q.2)

theorem edit_heads (x : Input) (k : Cell x) (v : Layer x) (b : Bool) (m : Measure x) :
    ∀ p ∈ edit x k v b m, p.2.length ≤ x.2.1.length := by
  cases b
  · exact trim_heads x _
  · exact trim_heads x _

def branch (x : Input) (G : Gram (Point x)) (k : Cell x) (v : Layer x) (b : Bool) (i : ℕ) :=
  iterate G (breadth x) (edit x k v b) i

theorem branch_fit (x : Input) (G : Gram (Point x)) (k : Cell x) (v : Layer x)
    (b : Bool) (i : ℕ) : FitsMix x (branch x G k v b i) (breadth x) (fresh x) := by
  cases i with
  | zero => exact blank_fit x
  | succ i =>
    refine ⟨iterate_size _ (breadth_pos x) _ _,?_,?_⟩
    · intro p hp
      rw [branch,iterate,shrink] at hp
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
      exact (sizeQ_inv_le _).trans (by rw [sizeQ_natCast]; unfold fresh; have := size_le_self (breadth x); omega)
    · intro p hp
      rw [branch,iterate,shrink] at hp
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
      have hh := edit_heads x k v b _ _ (List.getElem_mem j.isLt)
      exact hh

variable {x : Input} {u v : Measure x}

theorem FitsMix.scale (hu : FitsMix x u (breadth x) (fresh x)) {w : ℚ}
    (hw : sizeQ w ≤ price (block x)) : FitsMix x (times w u) (breadth x) (weightCap x) := by
  refine ⟨by simpa only [times,List.length_map] using hu.rows,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (sizeQ_mul_le _ _).trans (Nat.add_le_add hw (hu.bits q hq))
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hu.heads q hq

theorem FitsMix.choose (hu : FitsMix x u (breadth x) (fresh x))
    (hv : FitsMix x v (breadth x) (fresh x)) (j : Fin (block x)) :
    FitsMix x (Mixture.choose j u v) (breadth x + breadth x) (weightCap x) := by
  have hl := hu.scale (price_bounds j).1
  have hr := hv.scale (price_bounds j).2
  unfold Mixture.choose Mixture.combine
  refine ⟨?_,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hl.rows hr.rows
  · intro p hp
    exact (List.mem_append.mp hp).elim (hl.bits p) (hr.bits p)
  · intro p hp
    exact (List.mem_append.mp hp).elim (hl.heads p) (hr.heads p)

theorem back_fit (x : Input) (G : Oracle (Ix x) (block x)) (h n : ℕ) (k : Cell x) :
    FitsMix x ((program x).back G h n k) (breadth x + breadth x) (weightCap x) := by
  cases n with
  | zero =>
    have h0 := blank_fit x
    exact ⟨h0.rows.trans (Nat.le_add_right _ _),fun p hp => (h0.bits p hp).trans (Nat.le_add_left _ _),
      h0.heads⟩
  | succ n =>
    let v := (program x).back G (h+1) n
    exact (branch_fit x (G h k) k v false (repeats x)).choose
      (branch_fit x (G h k) k v true (repeats x)) k.2.2

#print axioms back_fit
end FPTASBoth.Ising.Uniform

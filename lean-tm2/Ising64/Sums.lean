import Ising64.Memory

/-! The same denominator clears every suffix of a list. This avoids
paying for denominator growth linear in the number of summands. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost

def sumCost (n c b d : ℕ) := n*c + n*(2*(n.size+b+d)+1)^2

variable {α : Type} {n c b d B D : ℕ} {l : List α} {f : α → TimeM ℚ}

theorem sum_wit (hp : 0 < D) (hn : l.length ≤ n) (hw : ∀ x ∈ l, Wit (f x).val D B) :
    Wit (sumL f l).val D (n*B) := by
  rw [sumL_val]
  refine (Wit.list_sum (B := B) hp ?_).mono (Nat.mul_le_mul_right _
    (by rw [List.length_map]; exact hn))
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact hw _ hx

theorem sum_time (hp : 0 < D) (hn : l.length ≤ n) (hb : B.size ≤ b) (hd : D.size ≤ d)
    (hw : ∀ x ∈ l, Wit (f x).val D B) (ht : ∀ x ∈ l, (f x).time ≤ c) :
    (sumL f l).time ≤ sumCost n c b d := by
  have hx : ∀ x ∈ l, sizeQ (f x).val ≤ n.size+b+d := by
    intro x h
    have hu := (hw x h).sizeQ_le
    omega
  have hs (j : ℕ) : sizeQ ((l.drop j).map fun x => (f x).val).sum ≤ n.size+b+d := by
    have h := sum_wit (f := f) hp (n := n) (l := l.drop j)
      (by rw [List.length_drop]; omega) (fun _ hj => hw _ (List.mem_of_mem_drop hj))
    rw [sumL_val] at h
    exact h.sizeQ_le.trans (Nat.add_le_add ((size_mul_le n B).trans (Nat.add_le_add_left hb _)) hd)
  exact (sumL_time_le f l _ hx hs).trans (Nat.add_le_add
    ((sum_map_le_mul l _ c ht).trans (Nat.mul_le_mul_right _ hn)) (Nat.mul_le_mul_right _ hn))

theorem sum_bounds (hp : 0 < D) (hn : l.length ≤ n) (hb : B.size ≤ b) (hd : D.size ≤ d)
    (h : ∀ x ∈ l, Wit (f x).val D B ∧ (f x).time ≤ c) :
    Wit (sumL f l).val D (n*B) ∧ (sumL f l).time ≤ sumCost n c b d :=
  ⟨sum_wit hp hn (fun x hx => (h x hx).1),
    sum_time hp hn hb hd (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)⟩

#print axioms sum_bounds
end CriticalCounting.Threshold.Spin.Fast.Meter

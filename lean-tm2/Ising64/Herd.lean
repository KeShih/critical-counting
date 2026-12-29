import Ising64.Select

/-! Exact implementation of the original greedy rule on a pair
of stored arrays. The bound is quadratic in the batch width when
the number of choices and items are both bounded by that width. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks CriticalCounting.Walks.Cost

variable {n N M D B E F z : ℕ}

def greedy (M : ℕ) (w : Vec n) (K : Mat n) : TimeM (List (Fin n)) :=
  if h : 0 < n then do
    let G ← center w K
    let sc ← tab fun i => charge (G i i) 3
    moves G ⟨0,h⟩ M sc
  else charge [] 1

@[simp] theorem greedy_val (w : Vec n) (K : Mat n) :
    (greedy M w K).val = herd M w K := by
  unfold greedy herd
  split <;> simp

def greedyCost (N M z : ℕ) :=
  centerCost N z + (tabCost N 3 + (M*turnCost N z + 1))

theorem greedy_time {w : Vec n} {K : Mat n}
    (p : GramLimits n N D B E F z) (hm : M.size ≤ z)
    (hw : ∀ i, Wit (w i) D B) (hk : ∀ i j, Wit (K i j) E F) :
    (greedy M w K).time ≤ greedyCost N M z := by
  rw [greedy]
  split
  next h =>
    have hcenter := center_time p hw hk
    have hg := center_wit p.dw p.dk hw hk
    obtain ⟨hn,hz,hd,he,hD,hB,hE,hF⟩ := p
    have hN := (Nat.size_le_size hn).trans hz
    have hl : (D^2*E).size ≤ 4*z+4 := by
      have ht := size_pow_le D 2
      have hs := size_mul_le (D^2) E
      omega
    have hr : (F*(D+n*B)^2).size ≤ 10*z+10 := by
      have h1 := size_mul_le n B
      have h2 := size_add_le D (n*B)
      have h3 := size_pow_le (D+n*B) 2
      have h4 := size_mul_le F ((D+n*B)^2)
      omega
    have hstart (i : Fin n) : Wit (cgram w K i i) (D^2*E)
        ((2*0+1) * (F*(D+n*B)^2)) := by simpa only [mul_zero,zero_add,one_mul] using hg i i
    simp only [time_bind,center_val,tab_val,val_charge,greedyCost]
    exact Nat.add_le_add hcenter (Nat.add_le_add (tab_fin hn (fun _ => le_rfl))
      (moves_time (cgram w K) ⟨0,h⟩ hn hm hl hr hg M 0 (by omega) _ hstart))
  · rw [time_charge,greedyCost]
    omega

#print axioms greedy_val
#print axioms greedy_time
end CriticalCounting.Threshold.Spin.Fast.Meter

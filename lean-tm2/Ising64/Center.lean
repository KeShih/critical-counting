import Ising64.Sums

/-! Center a stored Gram matrix in quadratic time. The two vectors
of means and the grand mean are computed once. No symmetry is needed. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks CriticalCounting.Walks.Cost

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Mat (n : ℕ) := Fin n → Vec n

variable {n N D B E F z : ℕ}

def inner (w x : Vec n) : TimeM ℚ :=
  sumL (fun i => do
    let u ← charge (w i,x i) 4
    mulQ u.1 u.2) (List.finRange n)

@[simp] theorem inner_val (w x : Vec n) :
    (inner w x).val = ∑ i, w i * x i := by
  rw [inner,sumL_val,Fin.sum_univ_def]
  rfl

def adjust (x r c t : ℚ) : TimeM ℚ := do
  let u ← subQ x r
  let v ← subQ u c
  let y ← addQ v t
  charge y 8

def center (w : Vec n) (K : Mat n) : TimeM (Mat n) := do
  let rows ← tab fun i => inner w (K i)
  let cols ← tab fun j => inner w (fun i => K i j)
  let t ← inner w rows
  tab fun i => tab fun j => adjust (K i j) (rows i) (cols j) t

@[simp] theorem center_val (w : Vec n) (K : Mat n) :
    (center w K).val = cgram w K := by
  funext i j
  simp only [center,val_bind,tab_val,inner_val,adjust,subQ_val,addQ_val,val_charge,cgram]
  simp only [mul_sum,mul_assoc]

theorem mean_wit {w x : Vec n} (hd : 0 < D) (he : 0 < E)
    (hw : ∀ i, Wit (w i) D B) (hx : ∀ i, Wit (x i) E F) :
    Wit (∑ i, w i * x i) (D*E) (n*(B*F)) := by
  simpa only [card_univ,Fintype.card_fin] using
    Wit.finset_sum (s := univ) (f := fun i => w i * x i)
      (Nat.mul_pos hd he) (fun i _ => (hw i).mul (hx i))

theorem center_wit {w : Vec n} {K : Mat n} (hd : 0 < D) (he : 0 < E)
    (hw : ∀ i, Wit (w i) D B) (hk : ∀ i j, Wit (K i j) E F) (i j : Fin n) :
    Wit (cgram w K i j) (D^2*E) (F*(D+n*B)^2) := by
  have hR (i) := mean_wit hd he hw (hk i)
  have hC := mean_wit hd he hw (fun i => hk i j)
  have hT := mean_wit hd (Nat.mul_pos hd he) hw hR
  have ht := hT.congr_D (show D*(D*E) = D^2*E by ring)
  simp only [mul_sum,← mul_assoc] at ht
  have hu := ((hk i j).scale (pow_pos hd 2)).congr_D (show E*D^2 = D^2*E by ring)
  have hr := ((hR i).scale hd).congr_D (show D*E*D = D^2*E by ring)
  have hc := (hC.scale hd).congr_D (show D*E*D = D^2*E by ring)
  exact (((hu.sub hr).sub hc).add ht).mono (le_of_eq (by ring))

/-- Here z bounds the binary length of each of the original
denominators, numerator bounds and loop lengths. -/
def scalar (z : ℕ) := (2*(100*z+100)+1)^2

theorem arithmetic {a b : ℚ} (ha : sizeQ a ≤ 100*z+100) (hb : sizeQ b ≤ 100*z+100) :
    (sizeQ a + sizeQ b + 1)^2 ≤ scalar z :=
  Nat.pow_le_pow_left (by omega) 2

def innerCost (N z : ℕ) := N*(4+scalar z) + N*scalar z

theorem inner_time {w x : Vec n} (hn : n ≤ N) (hz : N.size ≤ z)
    (hd : 0 < D) (he : 0 < E) (hs : D.size+B.size+E.size+F.size ≤ 50*z+50)
    (hw : ∀ i, Wit (w i) D B) (hx : ∀ i, Wit (x i) E F) :
    (inner w x).time ≤ innerCost N z := by
  unfold inner
  refine (sum_time (Nat.mul_pos hd he) (by simpa using hn :
    (List.finRange n).length ≤ N) (size_mul_le B F) (size_mul_le D E)
    (fun i _ => (hw i).mul (hx i)) (c := 4+scalar z) ?_).trans ?_
  · intro i _
    simp only [time_bind,time_charge,val_charge,mulQ_time]
    exact Nat.add_le_add_left (arithmetic ((hw i).sizeQ_le.trans (by omega))
      ((hx i).sizeQ_le.trans (by omega))) _
  · exact Nat.add_le_add le_rfl
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))

def adjustCost (z : ℕ) := scalar z + (scalar z + (scalar z + 8))

theorem adjust_time {x r c t : ℚ}
    (hx : sizeQ x ≤ 8*z+8) (hr : sizeQ r ≤ 8*z+8)
    (hc : sizeQ c ≤ 8*z+8) (ht : sizeQ t ≤ 12*z+12) :
    (adjust x r c t).time ≤ adjustCost z := by
  have hu := sizeQ_sub_le x r
  have hv := sizeQ_sub_le (x-r) c
  simp only [adjust,time_bind,subQ_time,subQ_val,addQ_time,time_charge,adjustCost]
  exact Nat.add_le_add (arithmetic (by omega) (by omega))
    (Nat.add_le_add (arithmetic (by omega) (by omega))
      (Nat.add_le_add (arithmetic (by omega) (by omega)) le_rfl))

def tabCost (n c : ℕ) := 1+n*(c+8)
theorem tab_fin {α : Type} {f : Fin n → TimeM α} {c : ℕ}
    (hn : n ≤ N) (h : ∀ i, (f i).time ≤ c) : (tab f).time ≤ tabCost N c := by
  have ht := tab_time h
  rw [Fintype.card_fin] at ht
  exact ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)

structure GramLimits (n N D B E F z : ℕ) : Prop where
  len : n ≤ N
  cap : N.size ≤ z
  dw : 0 < D
  dk : 0 < E
  wd : D.size ≤ z
  wn : B.size ≤ z
  kd : E.size ≤ z
  kn : F.size ≤ z

def centerCost (N z : ℕ) :=
  tabCost N (innerCost N z) + (tabCost N (innerCost N z) +
    (innerCost N z + tabCost N (tabCost N (adjustCost z))))

theorem center_time {w : Vec n} {K : Mat n}
    (p : GramLimits n N D B E F z) (hw : ∀ i, Wit (w i) D B)
    (hk : ∀ i j, Wit (K i j) E F) :
    (center w K).time ≤ centerCost N z := by
  obtain ⟨hn,hz,hd,he,hD,hB,hE,hF⟩ := p
  have hN := (Nat.size_le_size hn).trans hz
  have h₁ := size_mul_le D E
  have h₂ := size_mul_le B F
  have h₃ := size_mul_le n (B*F)
  have hR (i) := mean_wit hd he hw (hk i)
  have hC (j) := mean_wit hd he hw (fun i => hk i j)
  have hT := mean_wit hd (Nat.mul_pos hd he) hw hR
  have h₄ := size_mul_le D (D*E)
  have h₅ := size_mul_le B (n*(B*F))
  have h₆ := size_mul_le n (B*(n*(B*F)))
  simp only [center,time_bind,tab_val,inner_val,centerCost]
  exact Nat.add_le_add (tab_fin hn (fun i => inner_time hn hz hd he (by omega) hw (hk i)))
    (Nat.add_le_add (tab_fin hn (fun j => inner_time hn hz hd he (by omega) hw
      (fun i => hk i j))) (Nat.add_le_add (inner_time hn hz hd (Nat.mul_pos hd he) (by omega) hw hR)
        (tab_fin hn (fun i => tab_fin hn (fun j => adjust_time
          ((hk i j).sizeQ_le.trans (by omega)) ((hR i).sizeQ_le.trans (by omega))
          ((hC j).sizeQ_le.trans (by omega)) (hT.sizeQ_le.trans (by omega)))))))

#print axioms center_val
#print axioms center_time
end CriticalCounting.Threshold.Spin.Fast.Meter

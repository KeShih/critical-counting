import Ising64.MergeGrid

/-! Exact common denominators for both candidate generators.
The input deck only needs a denominator per cell. At a restart the
cells are all at offset zero and hence have a common denominator. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open Finset CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.Table Mixture

variable {A : Type} {D F R M d : ℕ} {x m : Mix A} {r : ℚ}

theorem Grid.scale (h : Grid D m) (F : ℕ) : Grid (D*F) m :=
  fun p hp => (h p hp).scale F

theorem Grid.signed (h : Grid D m) (hr : Integral R r) : Grid (D*R) (mulR r m) := by
  intro p hp
  have h' := (List.mem_filter.mp hp).1
  rcases List.mem_cons.mp h' with rfl|h'
  · exact h.mass.mul ((Integral.one _).sub hr.absolute)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h'
  exact (h q hq).mul hr.absolute

variable [DecidableEq A]

theorem Grid.one_cut (C : Finset A) (keep : Bool) (a : A)
    (hr : Integral R r) (hm : Grid F m) (l : SList A) :
    Grid (F*R) (cutOne C keep a r m l) := by
  induction l with
  | nil => exact Grid.blank _
  | cons p l ih =>
    rcases p with ⟨b,σ⟩
    have hs : Integral R (signedRate σ r) := by
      unfold signedRate
      split
      · exact hr.neg
      · exact hr
    have hu : Grid (F*R) (retryMix a b σ r m) := by
      rw [retryMix]
      split
      · exact hm.signed hs
      · exact Grid.blank _
    rw [cutOne]
    split
    · cases keep
      · exact hu
      · exact hu.put _ _
    · exact ih.put _ _

theorem Grid.cut (C : Finset A) (keep : Bool) (a : A)
    (hr : Integral R r) (hx : Grid D x) (hm : Grid F m) :
    Grid (D*(F*R)) (Mixture.cut C keep a r x m) := by
  intro p hp
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
  exact Grid.times (hx q hq) (Grid.one_cut C keep a hr hm q.2) p hp

variable {E : Type} [DecidableEq E] {u v : Mix (Slot E)} {t : E → ℚ}

theorem Grid.trim (g : Grid D u) : Grid D (Mixture.trim (network E) u) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact g q hq

theorem trim_short [Fintype E] (u : Mix (Slot E)) :
    Short (Fintype.card E) (trim (network E) u) := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact length_le_card_of_headsNodup (network E) (headsNodup_retain _ q.2)

def rateDen (t : E → ℚ) (slot : Option (Slot E)) : ℕ :=
  match slot with
  | none => 1
  | some b => (t b.1).den

omit [DecidableEq E] in
theorem rateDen_pos (t : E → ℚ) (slot : Option (Slot E)) : 0 < rateDen t slot := by
  cases slot with
  | none => exact one_pos
  | some b => exact Rat.den_pos _

theorem pass_grid (j : Fin d) (slot : Option (Slot E)) (hu : Grid D u) (hv : Grid F v) :
    Grid (D*(F*rateDen t slot)) (passUpdate t j slot u v) := by
  apply Grid.trim
  cases slot with
  | none => exact hu.scale _
  | some b =>
    have hj : Integral (t b.1).den (((d:ℚ)-j.val-1)*t b.1) := by
      have h := Integral.self (t b.1)
      rw [sub_mul,sub_mul,one_mul]
      exact ((h.mul_nat _).sub (h.mul_nat _)).sub h
    exact Grid.cut _ _ _ hj hu hv

theorem take_grid (d : ℕ) (a : Slot E) (P : Finset (Slot E)) (slot : Option (Slot E))
    (hu : Grid D u) (hv : Grid F v) :
    Grid (D*F*rateDen t slot) (takeUpdate t d a P slot u v) := by
  apply Grid.trim
  cases slot with
  | none => exact Grid.blank _
  | some b =>
    have hc := Grid.cut (P ∪ both b) false a (Integral.one 1) hu hv
    rw [mul_one] at hc
    exact (hc.signed ((Integral.self _).mul_nat d)).put b true

omit [DecidableEq A] in
theorem choice_grid (j : Fin d) (hx : Grid M x) (hm : Grid M m) :
    Grid ((d-j.val)*M) (choose j x m) := by
  have hj : 0 < d-j.val := Nat.sub_pos_of_lt j.isLt
  have hw : Integral (d-j.val) (weightLeft j) := by
    refine ⟨(d:ℤ)-j.val-1,?_⟩
    rw [weightLeft,Nat.cast_sub j.isLt.le,
      div_mul_cancel₀ _ (by rw [← Nat.cast_sub j.isLt.le]; positivity)]
    push_cast
    rfl
  exact (Grid.times hw hx).append (Grid.times ((Integral.one _).sub hw) hm)

omit [DecidableEq A] in
theorem pool_grid [NeZero d] (w : Fin d → Mix A) (hw : ∀ i, Grid D (w i)) :
    Grid (d*D) (pool w) := by
  intro p hp
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hp
  exact Grid.times (Integral.inv (NeZero.pos d)) (hw i) p h

#print axioms pass_grid
#print axioms take_grid
end CriticalCounting.Threshold.Spin.Fast.Meter

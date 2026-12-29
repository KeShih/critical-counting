import Ising64.Table
import CriticalCounting.Walks.Cost.IsingBase

/-! Common denominators survive a merge because restoring mass resets
every selected weight to the original batch mass divided by M. -/
namespace CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Walks.Cost CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists Mixture

def Integral (D : ℕ) (x : ℚ) := ∃ z : ℤ, x * (D:ℚ) = z

variable {D F n M : ℕ} {x y : ℚ}

namespace Integral
theorem zero (D : ℕ) : Integral D 0 := ⟨0,by simp⟩
theorem one (D : ℕ) : Integral D 1 := ⟨D,by simp⟩
theorem nat (D i : ℕ) : Integral D i := ⟨(i:ℤ)*D,by simp⟩
theorem self (x : ℚ) : Integral x.den x := (Wit.self x).int
theorem inv (hp : 0 < D) : Integral D ((D:ℚ)⁻¹) := (Wit.inv_nat hp).int

theorem add (h : Integral D x) (k : Integral D y) : Integral D (x+y) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := k
  exact ⟨z+w,by rw [add_mul,hz,hw,Int.cast_add]⟩

theorem sub (h : Integral D x) (k : Integral D y) : Integral D (x-y) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := k
  exact ⟨z-w,by rw [sub_mul,hz,hw,Int.cast_sub]⟩

theorem neg (h : Integral D x) : Integral D (-x) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨-z,by rw [neg_mul,hz,Int.cast_neg]⟩

theorem absolute (h : Integral D x) : Integral D |x| := by
  obtain ⟨z,hz⟩ := h
  exact ⟨|z|,by rw [Int.cast_abs,← hz,abs_mul,Nat.abs_cast]⟩

theorem mul (h : Integral D x) (k : Integral F y) : Integral (D*F) (x*y) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := k
  exact ⟨z*w,by rw [Int.cast_mul,Nat.cast_mul,← hz,← hw]; ring⟩

theorem scale (h : Integral D x) (F : ℕ) : Integral (D*F) x := by
  simpa only [mul_one] using h.mul (one F)

theorem mul_nat (h : Integral D x) (i : ℕ) : Integral D ((i:ℚ)*x) := by
  simpa only [one_mul] using (nat 1 i).mul h

theorem list {l : List ℚ} (h : ∀ x ∈ l, Integral D x) : Integral D l.sum := by
  induction l with
  | nil => exact zero _
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h _ List.mem_cons_self).add (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

theorem as_wit (h : Integral D x) (hp : 0 < D) (hl : 0 ≤ x) (hu : x ≤ 1) : Wit x D D :=
  Wit.of_abs_le_one hp h (by rw [abs_of_nonneg hl]; exact hu)
end Integral

variable {A : Type} {m l r : Mix A}

def Grid (D : ℕ) (m : Mix A) : Prop := ∀ p ∈ m, Integral D p.1
def Short (n : ℕ) (m : Mix A) : Prop := ∀ p ∈ m, p.2.length ≤ n

theorem Grid.mass (g : Grid D m) : Integral D (Lists.mass m) := by
  apply Integral.list
  intro w hw
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
  exact g _ hp

theorem Grid.append (gl : Grid D l) (gr : Grid D r) : Grid D (l++r) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (gl _) (gr _)

theorem Grid.blank (D : ℕ) : Grid D (Mixture.blank (D := A)) := by
  intro p hp
  obtain rfl : p = (1,[]) := by simpa [Mixture.blank] using hp
  exact Integral.one _

theorem Grid.times (hw : Integral F x) (g : Grid D m) : Grid (F*D) (Mixture.times x m) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact hw.mul (g _ hq)

theorem Grid.put (g : Grid D m) (a : A) (b : Bool) : Grid D (Mixture.put a b m) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact g q hq

theorem Short.append (hl : Short n l) (hr : Short n r) : Short n (l++r) :=
  fun _ h => (List.mem_append.mp h).elim (hl _) (hr _)

theorem Short.blank (n : ℕ) : Short n (Mixture.blank (D := A)) := by simp [Short,Mixture.blank]

theorem Short.times (h : Short n m) (w : ℚ) : Short n (Mixture.times w m) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact h q hq

open scoped Classical

theorem prob_le_mass (hp : Positive m) (p) (h : p ∈ m) : p.1 ≤ mass m := by
  induction m with
  | nil => simp at h
  | cons q l ih =>
    have hl : Positive l := fun _ hy => hp _ (List.mem_cons_of_mem _ hy)
    rw [mass_cons]
    rcases List.mem_cons.mp h with rfl|hy
    · exact le_add_of_nonneg_right hl.mass_nonneg
    · exact (ih hl hy).trans (le_add_of_nonneg_left (hp _ List.mem_cons_self))

structure Slice (D : ℕ) (m : Mix A) : Prop where
  den : 0 < D
  grid : Grid D m
  pos : Positive m
  sub : mass m ≤ 1

theorem Slice.entry (h : Slice D m) (p) (hp : p ∈ m) : Wit p.1 D D :=
  (h.grid _ hp).as_wit h.den (h.pos _ hp) ((prob_le_mass h.pos p hp).trans h.sub)

theorem Slice.weight (h : Slice D m) : Wit (mass m) D D :=
  h.grid.mass.as_wit h.den h.pos.mass_nonneg h.sub

theorem Slice.take (h : Slice D m) (i : ℕ) : Slice D (m.take i) := by
  refine ⟨h.den,fun _ hy => h.grid _ (List.mem_of_mem_take hy),h.pos.take i,?_⟩
  exact (le_add_of_nonneg_right (a := mass (m.take i)) (h.pos.drop i).mass_nonneg).trans
    (by rw [← mass_append,List.take_append_drop]; exact h.sub)

theorem Slice.drop (h : Slice D m) (i : ℕ) : Slice D (m.drop i) := by
  refine ⟨h.den,fun _ hy => h.grid _ (List.mem_of_mem_drop hy),h.pos.drop i,?_⟩
  exact (le_add_of_nonneg_left (a := mass (m.drop i)) (h.pos.take i).mass_nonneg).trans
    (by rw [← mass_append,List.take_append_drop]; exact h.sub)

#print axioms Slice.entry
end CriticalCounting.Threshold.Spin.Fast.Meter

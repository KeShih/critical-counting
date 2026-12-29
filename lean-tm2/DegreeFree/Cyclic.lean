import DegreeFree.Order
import Mathlib.Data.Fintype.EquivFin

/-! Rotating any injection of the incident active edges into d places. -/

namespace CriticalCounting.Threshold.Spin.Order
open Finset
noncomputable section

variable {E : Type} {d : ℕ} {T : Finset E}

def fromPositions (pos : E → Equiv.Perm (Fin d))
    (hin : ∀ i, Set.InjOn (fun e => pos e i) T) : Order T d := by
  classical
  exact {
    pos := pos
    read := fun i j => if h : ∃ e ∈ T, (pos e i).val = j then some h.choose else none
    find := by
      intro i j e
      split
      next h =>
        rw [Option.some.injEq]
        constructor
        · rintro rfl
          exact h.choose_spec
        · intro he
          exact hin i h.choose_spec.1 he.1 (Fin.ext (h.choose_spec.2.trans he.2.symm))
      next h =>
        exact ⟨fun he => (by cases he), fun he => (h ⟨e,he⟩).elim⟩ }

def shift [NeZero d] (k : Fin d) : Equiv.Perm (Fin d) where
  toFun i := i + k
  invFun j := j - k
  left_inv _ := add_sub_cancel_right _ _
  right_inv _ := sub_add_cancel _ _

def cyclic [NeZero d] (a : E → Fin d) (ha : Set.InjOn a T) : Order T d :=
  fromPositions (fun e => shift (a e)) (fun i _ he _ hf h => ha he hf (add_left_cancel (a := i) h))

def place [NeZero d] (h : T.card ≤ d) (e : E) : Fin d := by
  classical
  exact if he : e ∈ T then
    Fin.castLE (by simpa using h : Fintype.card ↥T ≤ d) (Fintype.equivFin ↥T ⟨e,he⟩)
  else 0

theorem place_inj [NeZero d] (h : T.card ≤ d) : Set.InjOn (place h) T := by
  intro e he f hf heq
  have he' : e ∈ T := he
  have hf' : f ∈ T := hf
  simp only [place, dite_eq_left he', dite_eq_left hf'] at heq
  have hv := congrArg Fin.val heq
  have hh : (Fintype.equivFin ↥T) ⟨e,he'⟩ = (Fintype.equivFin ↥T) ⟨f,hf'⟩ := Fin.ext hv
  exact congrArg Subtype.val ((Fintype.equivFin ↥T).injective hh)

def standard [NeZero d] (h : T.card ≤ d) : Order T d :=
  cyclic (place h) (place_inj h)

end
end CriticalCounting.Threshold.Spin.Order

import DegreeFree.Switch
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

/-! Finite labelled loopless graphs. An edge may be stored in either order. -/

namespace CriticalCounting.Threshold.Spin
open Finset
variable {V E : Type}

def Ends (b : V × V) (v y : V) : Prop := b = (v,y) ∨ b = (y,v)

theorem Ends.symm {b : V × V} {v y : V} (h : Ends b v y) : Ends b y v := Or.symm h

theorem Ends.pair_eq {b : V × V} {v y : V} (h : Ends b v y) : pair b = pair (v,y) := by
  rcases h with rfl|rfl
  · rfl
  · exact pair_sym _ _

theorem Ends.incident {b : V × V} {v y : V} (h : Ends b v y) : b.1 = v ∨ b.2 = v := by
  rcases h with rfl|rfl <;> simp

theorem Ends.ne {b : V × V} {v y : V} (h : Ends b v y) (hb : b.1 ≠ b.2) : v ≠ y := by
  rcases h with rfl|rfl
  · exact hb
  · exact hb.symm

variable [DecidableEq V]

def other (v : V) (b : V × V) := if b.1 = v then b.2 else b.1

theorem ends_other {b : V × V} {v : V} (h : b.1 = v ∨ b.2 = v) : Ends b v (other v b) := by
  unfold other
  split
  · left
    rw [← ‹b.1 = v›]
  · right
    rw [← h.resolve_left ‹_›]

theorem Ends.other_eq {b : V × V} {v y : V} (h : Ends b v y) : other v b = y := by
  rcases h with rfl|rfl
  · simp [other]
  · by_cases hy : y = v <;> simp [other,hy]

def star (A : Finset E) (edge : E → V × V) (v : V) :=
  A.filter fun e => (edge e).1 = v ∨ (edge e).2 = v

def degree (A : Finset E) (edge : E → V × V) (v : V) := (star A edge v).card

structure Feasible (A : Finset E) (edge : E → V × V) (d : ℕ) : Prop where
  simple : ∀ e ∈ A, (edge e).1 ≠ (edge e).2
  bound : ∀ v, degree A edge v ≤ d+1

variable {A B : Finset E} {edge : E → V × V} {d : ℕ} {v y : V} {e : E}

theorem degree_mono (hs : B ⊆ A) (edge : E → V × V) (v : V) :
    degree B edge v ≤ degree A edge v :=
  card_le_card (filter_subset_filter _ hs)

theorem Feasible.mono (h : Feasible A edge d) (hs : B ⊆ A) : Feasible B edge d :=
  ⟨fun _ he => h.simple _ (hs he),fun v => (degree_mono hs _ _).trans (h.bound v)⟩

theorem degree_zero (hv : Isolated A edge v) : degree A edge v = 0 := by
  rw [degree, card_eq_zero, star, filter_eq_empty_iff]
  intro e he
  exact not_or.mpr (hv e he)

theorem isolated_zero (hv : degree A edge v = 0) : Isolated A edge v := by
  rw [degree, card_eq_zero, star, filter_eq_empty_iff] at hv
  exact fun e he => not_or.mp (hv he)

variable [DecidableEq E]

theorem degree_insert (he : e ∉ A) (edge : E → V × V) (v : V) :
    degree (insert e A) edge v = degree A edge v +
      (if (edge e).1 = v ∨ (edge e).2 = v then 1 else 0) := by
  simp only [degree, star, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [he])]
  · simp

theorem degree_insert_ends (he : e ∉ A) (hb : Ends (edge e) v y) :
    degree (insert e A) edge v = degree A edge v + 1 := by
  rw [degree_insert he, ite_eq_left hb.incident]

theorem degree_erase (he : e ∈ A) (hb : Ends (edge e) v y) :
    degree A edge v = degree (A.erase e) edge v + 1 := by
  have hh := degree_insert_ends (notMem_erase e A) hb
  rwa [insert_erase he] at hh

theorem erase_star (A : Finset E) (edge : E → V × V) (v : V) :
    Isolated (A \ star A edge v) edge v := by
  intro e he
  obtain ⟨h,h'⟩ := mem_sdiff.mp he
  exact not_or.mp fun h₁ => h' (mem_filter.mpr ⟨h,h₁⟩)

end CriticalCounting.Threshold.Spin

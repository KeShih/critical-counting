import FPTASBoth.Ising.Spec

/-! The varying insertion number is part of the input to one uniform computation. -/

open Turing.MultiTapeTM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising

abbrev Query (Δ : ℕ) := Checked Δ × ℕ
abbrev encQuery (Δ : ℕ) : Query Δ ↪ List Bool := encProd (encChecked Δ) encUnary

variable {Δ : ℕ}

def countM (Δ : ℕ) (x : Checked Δ) : ℕ :=
  Mpar x.val.1 x.val.2.1.length Δ (eps x.val.2.2)

def countJ (Δ : ℕ) (x : Checked Δ) : ℕ :=
  Jpar x.val.1 x.val.2.1.length Δ (eps x.val.2.2)

/-- The mandatory work in one query includes the port network, stored table
and answer to the singleton query. Out-of-range indices have value zero. -/
def rawInsert (hΔ : 3 ≤ Δ) (p : Query Δ) : ℚ :=
  if h : p.2 < p.1.val.2.1.length then
    insHat (graph p.1) (fits p.1) (by omega) (countM Δ p.1) (countJ Δ p.1) ⟨p.2,h⟩
  else 0

def clipped (hΔ : 3 ≤ Δ) (p : Query Δ) : ℚ :=
  clip (Δ - 1) (rawInsert hΔ p)

theorem map_range_fin {α : Type} (n : ℕ) (f : Fin n → α) (g : ℕ → α)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map, List.getElem_map, List.getElem_range, h, List.getElem_finRange] <;> rfl

theorem normalized_eq (hΔ : 3 ≤ Δ) (x : Checked Δ) :
    normalized Δ x = ((List.range x.val.2.1.length).map fun k => clipped hΔ (x,k)).prod := by
  rw [normalized, isingAlg, dif_pos (And.intro hΔ (fits x))]
  refine congrArg List.prod (map_range_fin _ _ _ ?_)
  intro k
  simp only [clipped, rawInsert, dif_pos k.isLt, countM, countJ, Fin.eta]

end FPTASBoth.Ising


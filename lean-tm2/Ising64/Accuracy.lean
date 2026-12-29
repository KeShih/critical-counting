import Ising64.Tolerance
import Ising64.Stability
import Ising64.Core

/-! A single function for all degrees, both signs and both critical endpoints.
Its only inputs are the vertex count, ordered edge rows and a rational tolerance. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

def shortRow (s : ℕ) (r : Row) : Row := (r.1,r.2.1,rounded s r.2.2)

def prepare (n : ℕ) (rows : List Row) (ε : ℚ) : Input :=
  let q := precision ε
  (n,rows.map (shortRow (scale n q)),q)

def run (n : ℕ) (rows : List Row) (ε : ℚ) : ℚ := core (prepare n rows ε)

variable {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : Sym2 (Fin n) → ℚ) (ε : ℚ)

theorem prepare_eq :
    prepare n ((simpleEdges G).map (row β)) ε =
      ofGraph G (rounded (scale n (precision ε)) ∘ β) (precision ε) := by
  simp only [prepare,ofGraph,List.map_map]
  rfl

theorem accuracy (hΔ : 3 ≤ Δ) (hd : G.maxDegree ≤ Δ)
    (hb : ∀ e ∈ G.edgeSet, ((Δ:ℚ)-2) / Δ ≤ β e ∧ β e ≤ (Δ:ℚ) / (Δ-2))
    (hp : 0 < ε) (he : ε ≤ 1) :
    0 < Paper.partition G β ∧
    |(run n ((simpleEdges G).map (row β)) ε:ℝ) / Paper.partition G β - 1| ≤ (ε:ℝ) := by
  let q := precision ε
  have hq : (1:ℝ) ≤ q := by exact_mod_cast precision_pos ε
  have h := perturbation G β q hΔ hb (precision_pos ε)
  have k := core_correct G (rounded (scale n q) ∘ β) q hΔ hd
    (fun e he => rounded_band _ hΔ (hb e he)) (precision_pos ε)
  rw [run,prepare_eq]
  exact ⟨h.1,(compose k.1 (one_div_le_one_div_of_le zero_lt_one hq |>.trans (by norm_num))
    k.2 h.2).trans (precision_error hp he)⟩

#print axioms accuracy
end FPTASBoth.Ising.Explicit

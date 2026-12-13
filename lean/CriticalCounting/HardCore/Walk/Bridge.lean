import CriticalCounting.HardCore.History
import CriticalCounting.HardCore.Walk.Basic

/-!
# Bridge: port numberings bound the degree

The hard-core development (`HardCore/History.lean`) describes the graph through a
`PortNumbering G d` (each vertex has `d + 1` slots, each either missing or pointing to a
neighbour, every neighbour being reached). Appendix C (`Walk/`) assumes maximum degree
`≤ Δ = d + 1`; this file shows that a port numbering provides it, so the (G1) bounds of
`Walk/Bootstrap.lean` and `Walk/Completion.lean` apply to the graphs of the hard-core algorithm.

Paper, Appendix C: "A directed state chooses among `d` nonreverse slots, with missing slots
terminating the walk." No deviation.
-/

namespace CriticalCounting.HardCore.Walk

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- A port numbering with `d + 1` slots bounds every degree by `d + 1`. -/
theorem degree_le_of_portNumbering (P : PortNumbering G d) (v : V) : G.degree v ≤ d + 1 := by
  rw [← G.card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset v ⊆ univ.biUnion (fun i : Fin (d + 1) => (P.nbr v i).toFinset) := by
    intro w hw
    rw [G.mem_neighborFinset, P.adj_iff] at hw
    obtain ⟨i, hi⟩ := hw
    rw [mem_biUnion]
    exact ⟨i, mem_univ _, by rw [hi]; simp⟩
  calc (G.neighborFinset v).card
      ≤ (univ.biUnion (fun i : Fin (d + 1) => (P.nbr v i).toFinset)).card := card_le_card hsub
    _ ≤ ∑ i : Fin (d + 1), (P.nbr v i).toFinset.card := card_biUnion_le
    _ ≤ ∑ _i : Fin (d + 1), 1 := sum_le_sum fun i _ => by
        cases P.nbr v i <;> simp
    _ = d + 1 := by simp

end CriticalCounting.HardCore.Walk

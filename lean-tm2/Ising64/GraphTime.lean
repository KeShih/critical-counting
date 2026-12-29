import Ising64.Evaluate

/-! Discharge the layout, size and coupling conditions on every eligible
simple graph. The cost contains no parameter depending on a degree bound. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Fast
open CriticalCounting.Threshold.Spin.Fast.Meter FPTASBoth.Ising.Uniform
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

variable {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : Sym2 (Fin n) → ℚ)
  (ε : ℚ) (hΔ : 3 ≤ Δ) (hd : G.maxDegree ≤ Δ)
  (hb : ∀ e ∈ G.edgeSet, ((Δ:ℚ)-2) / Δ ≤ β e ∧ β e ≤ (Δ:ℚ) / (Δ-2))

include hΔ hb in
theorem regular_graph : Regular ((simpleEdges G).map (row β)) := by
  intro r hr
  obtain ⟨i,j,_,ha,rfl⟩ := (mem_ofGraph G β 0 r).mp hr
  exact band_bounds hΔ (hb s(i,j) ha)

theorem vertices_le (n q : ℕ) : n ≤ unitSize (scale n q) :=
  (Nat.le_add_right n 3).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos q)).trans (unit_lower n q))

include hΔ hb in
theorem dimensions_graph :
    Dimensions (prepare n ((simpleEdges G).map (row β)) ε) (scale n (precision ε)) := by
  constructor
  · rw [prepare_eq]
    exact ofFits (graph_size _ _ _)
  · exact vertices_le _ _
  · intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact rounded_small _ (regular_graph G β hΔ hb _ hr)

include hΔ hd hb in
theorem graph_time :
    (charged n ((simpleEdges G).map (row β)) ε).time ≤
      8*inputBits n ((simpleEdges G).map (row β)) ε + workBound (scale n (precision ε)) := by
  apply charged_time (regular_graph G β hΔ hb) (dimensions_graph G β ε hΔ hb)
  rw [prepare_eq]
  exact admissible hΔ ⟨_,accepts_ofGraph G (rounded (scale n (precision ε)) ∘ β)
    (precision ε) hd (fun e he => rounded_band _ hΔ (hb e he))⟩

#print axioms dimensions_graph
#print axioms graph_time
end FPTASBoth.Ising.Explicit

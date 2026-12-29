import FPTASBoth.Ising.Budget
import FPTASBoth.Ising.Correct

/-! No padding by the magnitude of a rational weight is needed. -/

open Turing Turing.MultiTapeTM CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising

variable {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (β : Sym2 (Fin n) → ℚ)

theorem row_length (p : Fin n × Fin n) :
    (encRow (row β p)).length ≤ 4*n + 2 * sizeQ (β s(p.1,p.2)) + 5 := by
  have hu := (size_le_self p.1.val).trans p.1.isLt.le
  have hv := (size_le_self p.2.val).trans p.2.isLt.le
  have hb := (sizeQ_encRat (β s(p.1,p.2))).2
  simp only [encRow, row, length_encProd, encNat_apply, Nat.size_eq_bits_len]
  omega

theorem graph_length (m : ℕ) :
    (encInput (ofGraph G β m)).length ≤
      2*n + 2 + m + 2*G.edgeFinset.card +
        4 * (∑ e ∈ G.edgeFinset, (4*n + 2 * sizeQ (β e) + 5)) := by
  have hc : (simpleEdges G).length = G.edgeFinset.card := by
    simpa using (sum_simpleEdges G (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl))
  have hs :
      (((simpleEdges G).map (row β)).map fun r => (encRow r).length).sum ≤
        ∑ e ∈ G.edgeFinset, (4*n + 2 * sizeQ (β e) + 5) := by
    rw [List.map_map, ← Fin.sum_univ_fun_getElem,
      ← sum_simpleEdges G (fun p => 4*n + 2 * sizeQ (β s(p.1,p.2)) + 5)
        (fun e => 4*n + 2 * sizeQ (β e) + 5) (fun _ _ _ => rfl)]
    exact Finset.sum_le_sum fun i _ => row_length β _
  simp only [encInput_length, ofGraph, List.length_map, hc]
  omega

/-- The unary precision request for any desired positive relative error. -/
theorem algorithm_correct_eps (hΔ : 3 ≤ Δ) (hd : G.maxDegree ≤ Δ)
    (hb : ∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2))
    {ε : ℝ} (hε : 0 < ε) :
    0 < Paper.partition G β ∧
      |(algorithm Δ (ofGraph G β ⌈1 / ε⌉₊) : ℝ) / Paper.partition G β - 1| ≤ ε := by
  have hp : 0 < 1 / ε := by positivity
  have hm : 1 ≤ ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr hp
  obtain ⟨hz,ha⟩ := algorithm_correct G β _ hΔ hd hb hm
  have h := one_div_le_one_div_of_le hp (Nat.le_ceil (1 / ε))
  rw [one_div_one_div] at h
  exact ⟨hz,ha.trans h⟩

end FPTASBoth.Ising


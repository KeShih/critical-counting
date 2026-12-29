import FPTASBoth.Precision
import FPTASBoth.Ising.Coverage
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Graph input size is charged by endpoint lengths, precision and binary
weight lengths. A single machine covers every requested accuracy. -/
open Turing Turing.MultiTapeTM CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
namespace FPTASBoth.Ising

theorem accuracy {Δ : ℕ} (hΔ : 3 ≤ Δ)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : Sym2 (Fin n) → ℚ)
    (hd : G.maxDegree ≤ Δ)
    (hb : ∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2))
    (ε : ℝ) (hε : 0 < ε) :
    0 < Paper.partition G β ∧
    |(algorithm Δ (ofGraph G β ⌈1 / ε⌉₊) : ℝ) / Paper.partition G β - 1| ≤ ε := by
  obtain ⟨hm,hi,_⟩ := precision_bounds hε
  obtain ⟨hz,he⟩ := algorithm_correct G β _ hΔ hd hb hm
  exact ⟨hz,he.trans hi⟩

theorem graph_time {Δ : ℕ} (M : TM2ComputableInPolyTime encInput encRat (algorithm Δ))
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : Sym2 (Fin n) → ℚ)
    (m : ℕ) :
    (M.outputsFun (ofGraph G β m)).steps ≤
      M.time.eval (2*n + 2 + m + 2*G.edgeFinset.card +
        4 * (∑ e ∈ G.edgeFinset, (4*n + 2 * sizeQ (β e) + 5))) := by
  refine (M.outputsFun _).steps_le_m.trans ?_
  have hlen := graph_length G β m
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen i)

#print axioms accuracy
#print axioms graph_time
end FPTASBoth.Ising

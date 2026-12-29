import FPTASBoth.Ising.Precision
import FPTASBoth.Ising.Machine

/-! Graph input size is charged by endpoint lengths, precision and binary
weight lengths. A single machine covers every requested accuracy. -/
open Turing Turing.MultiTapeTM CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
namespace FPTASBoth.Ising

theorem relative_error (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ f : Input → ℚ, ∃ M : TM2ComputableInPolyTime encInput encRat f,
      (∀ k, Finite (M.tm.Γ k)) ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (β : Sym2 (Fin n) → ℚ), G.maxDegree ≤ Δ →
        (∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2)) →
        ∀ ε : ℝ, 0 < ε →
          0 < Paper.partition G β ∧
          |(f (ofGraph G β ⌈1 / ε⌉₊) : ℝ) / Paper.partition G β - 1| ≤ ε ∧
          (M.outputsFun (ofGraph G β ⌈1 / ε⌉₊)).steps ≤
            M.time.eval (2*n + 2 + ⌈1 / ε⌉₊ + 2*G.edgeFinset.card +
              4 * (∑ e ∈ G.edgeFinset, (4*n + 2 * sizeQ (β e) + 5))) := by
  obtain ⟨M,hM⟩ := finite_machine Δ hΔ
  refine ⟨algorithm Δ,M,hM,?_⟩
  intro n G _ β hd hb ε hε
  obtain ⟨hz,he⟩ := accuracy hΔ G β hd hb ε hε
  exact ⟨hz,he,graph_time M G β _⟩

#print axioms relative_error
end FPTASBoth.Ising

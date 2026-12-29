import DegreeFree.Machine.Run
import FPTASBoth.Ising.Precision

/-!
# A degree-independent machine for the critical zero-field Ising model

The user requests a positive relative error ε via the unary integer
⌈1 / ε⌉. The time polynomial of the finite-alphabet TM2 is chosen once,
before the graph, degree, edge weights and requested accuracy.
-/
open Turing Turing.MultiTapeTM CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising.Uniform

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : Sym2 (Fin n) → ℚ)

/-- Total binary size of the rational weights on actual edges. -/
def weightBits := ∑ e ∈ G.edgeFinset, sizeQ (β e)

theorem input_length (q : ℕ) :
    (encInput (ofGraph G β q)).length ≤
      2*n + 2 + q + (16*n + 22)*G.edgeFinset.card + 8*weightBits G β := by
  refine (graph_length G β q).trans_eq ?_
  simp only [weightBits,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    ← Finset.mul_sum]
  ring

theorem graph_time (M : TM2ComputableInPolyTime encInput encRat run) (q : ℕ) :
    (M.outputsFun (ofGraph G β q)).steps ≤
      M.time.eval (2*n + 2 + q + (16*n + 22)*G.edgeFinset.card + 8*weightBits G β) := by
  refine (M.outputsFun _).steps_le_m.trans ?_
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (input_length G β q) i)

/-- Uniform deterministic FPTAS. The two endpoints and mixtures of
ferromagnetic and antiferromagnetic edge weights are all allowed. -/
theorem relative_error :
    ∃ f : Input → ℚ, ∃ M : TM2ComputableInPolyTime encInput encRat f,
      (∀ k, Finite (M.tm.Γ k)) ∧
      ∀ Δ : ℕ, 3 ≤ Δ →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (β : Sym2 (Fin n) → ℚ), G.maxDegree ≤ Δ →
        (∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2)) →
        ∀ ε : ℝ, 0 < ε →
          0 < Paper.partition G β ∧
          |(f (ofGraph G β ⌈1 / ε⌉₊) : ℝ) / Paper.partition G β - 1| ≤ ε ∧
          (M.outputsFun (ofGraph G β ⌈1 / ε⌉₊)).steps ≤
            M.time.eval (2*n + 2 + ⌈1 / ε⌉₊ +
              (16*n + 22)*G.edgeFinset.card + 8*weightBits G β) := by
  obtain ⟨M,hM⟩ := finite_machine
  refine ⟨run,M,hM,?_⟩
  intro Δ hΔ n G _ β hd hb ε hε
  obtain ⟨hq,hi,_⟩ := precision_bounds hε
  obtain ⟨hz,he⟩ := run_correct G β _ hΔ hd hb hq
  exact ⟨hz,he.trans hi,graph_time G β M _⟩

#print axioms input_length
#print axioms graph_time
#print axioms relative_error
end FPTASBoth.Ising.Uniform

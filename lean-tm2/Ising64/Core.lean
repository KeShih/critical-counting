import Ising64.Schedule
import Ising64.Reconstruct

/-! Evaluate first on logarithmic-length edge weights. The next step
will prove that rounding to this format fits into the error budget. -/
open Finset CriticalCounting.Threshold.Spin CriticalCounting.Ising
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising.Explicit
open FPTASBoth.Ising.Uniform

def core (x : Input) : ℚ :=
  factor x * Fast.normalized (layout x) (interaction x) (scale x.1 x.2.2)

variable {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : Sym2 (Fin n) → ℚ) (q : ℕ)

theorem core_correct (hΔ : 3 ≤ Δ) (hd : G.maxDegree ≤ Δ)
    (hb : ∀ e ∈ G.edgeSet, ((Δ:ℚ)-2) / Δ ≤ β e ∧ β e ≤ (Δ:ℚ) / (Δ-2))
    (hq : 1 ≤ q) :
    0 < Paper.partition G β ∧
    |(core (ofGraph G β q):ℝ) / Paper.partition G β - 1| ≤ 1 / q := by
  have h := accepts_ofGraph G β q hd hb
  let x : Checked Δ := ⟨ofGraph G β q,h⟩
  have hs := no_loops G β q h
  have ha := Fast.normalized_accuracy (block_ge x.val) (valid_layout x hs) (feasible x hs)
    (admissible hΔ x) (graph_size G β q) hq
  rw [normalized_eq_graph x,graph_eq G β q h] at ha
  have hp : ∀ e ∈ G.edgeSet, 0 < β e := fun e he => (Paper.coupling_bound hΔ (hb e he)).1
  have hf : 0 < Paper.prefactor G β := by
    apply mul_pos (by positivity)
    exact prod_pos fun e he => div_pos
      (add_pos (hp e (SimpleGraph.mem_edgeFinset.mp he)) zero_lt_one) (by norm_num)
  have hf' : (0:ℝ) < Paper.prefactor G β := by exact_mod_cast hf
  rw [Paper.partition_eq G β hp,core,factor_ofGraph,Rat.cast_mul,mul_div_mul_left _ _ hf'.ne']
  exact ⟨mul_pos hf' ha.1,ha.2⟩

#print axioms core_correct
end FPTASBoth.Ising.Explicit

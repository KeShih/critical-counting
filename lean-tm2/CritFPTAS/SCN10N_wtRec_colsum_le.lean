import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `wtRec_colsum_le`

Proves the frozen node `SCN10Nodes.wtRec_colsum_le` (`proof/levels.md:143`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section LowAct

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `proof/levels.md:143`: if `(d+1)θ ≤ 1/2` then the column sums of `wtRec` are at most `2c₀`. -/
theorem wtRec_colsum_le_proof [Fintype V] {d : ℕ} {c₀ θ : ℝ} (hc : 0 ≤ c₀) (hθ : 0 ≤ θ)
    (hθd : ((d : ℝ) + 1) * θ ≤ 1 / 2) (hdeg : ∀ v, G.degree v ≤ d + 1) (L : ℕ) (z : V) :
    ∑ x, wtRec G c₀ θ L x z ≤ 2 * c₀ := by
  induction L with
  | zero =>
    have h0 : ∑ x : V, wtRec G c₀ θ 0 x z = c₀ := by
      simp [wtRec]
    linarith
  | succ L ih =>
    have hsplit :
        ∑ x : V, wtRec G c₀ θ (L + 1) x z =
          c₀ + θ * ∑ x : V, ∑ w ∈ univ.filter (G.Adj x), wtRec G c₀ θ L w z := by
      simp only [wtRec, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte]
    have hswap :
        ∑ x : V, ∑ w ∈ univ.filter (G.Adj x), wtRec G c₀ θ L w z =
          ∑ w : V, (G.degree w : ℝ) * wtRec G c₀ θ L w z := by
      calc ∑ x : V, ∑ w ∈ univ.filter (G.Adj x), wtRec G c₀ θ L w z
          = ∑ x : V, ∑ w : V, if G.Adj x w then wtRec G c₀ θ L w z else 0 := by
              refine sum_congr rfl fun x _ => ?_
              rw [sum_filter]
        _ = ∑ w : V, ∑ x : V, if G.Adj x w then wtRec G c₀ θ L w z else 0 := sum_comm
        _ = ∑ w : V, ∑ x ∈ univ.filter (G.Adj w), wtRec G c₀ θ L w z := by
              refine sum_congr rfl fun w _ => ?_
              rw [sum_filter]
              refine sum_congr rfl fun x _ => ?_
              exact if_congr (G.adj_comm x w) rfl rfl
        _ = ∑ w : V, ((univ.filter (G.Adj w)).card : ℝ) * wtRec G c₀ θ L w z := by
              refine sum_congr rfl fun w _ => ?_
              rw [sum_const, nsmul_eq_mul]
        _ = ∑ w : V, (G.degree w : ℝ) * wtRec G c₀ θ L w z := by
              refine sum_congr rfl fun w _ => ?_
              have hnf : univ.filter (G.Adj w) = G.neighborFinset w := by
                ext x
                simp [SimpleGraph.mem_neighborFinset]
              rw [hnf, SimpleGraph.card_neighborFinset_eq_degree]
    have hdegSum :
        ∑ w : V, (G.degree w : ℝ) * wtRec G c₀ θ L w z ≤
          ((d : ℝ) + 1) * ∑ w : V, wtRec G c₀ θ L w z := by
      rw [mul_sum]
      refine sum_le_sum fun w _ => ?_
      have hdw : (G.degree w : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg w
      exact mul_le_mul_of_nonneg_right hdw (wtRec_nonneg hc hθ L w z)
    have hS0 : 0 ≤ ∑ w : V, wtRec G c₀ θ L w z :=
      sum_nonneg fun w _ => wtRec_nonneg hc hθ L w z
    have hstep :
        θ * ∑ x : V, ∑ w ∈ univ.filter (G.Adj x), wtRec G c₀ θ L w z ≤ c₀ := by
      calc θ * ∑ x : V, ∑ w ∈ univ.filter (G.Adj x), wtRec G c₀ θ L w z
          = θ * ∑ w : V, (G.degree w : ℝ) * wtRec G c₀ θ L w z := by rw [hswap]
        _ ≤ θ * (((d : ℝ) + 1) * ∑ w : V, wtRec G c₀ θ L w z) :=
            mul_le_mul_of_nonneg_left hdegSum hθ
        _ = (((d : ℝ) + 1) * θ) * ∑ w : V, wtRec G c₀ θ L w z := by ring
        _ ≤ (1 / 2) * (2 * c₀) := mul_le_mul hθd ih hS0 (by norm_num)
        _ = c₀ := by ring
    linarith

end LowAct

end CritFPTAS.SCN10

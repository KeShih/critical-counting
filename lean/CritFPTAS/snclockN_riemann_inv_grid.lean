import CritFPTAS.SCClockAPI

/-!
# snclock node `riemann_inv_grid` (RIEMANN-LOG, review item 5b)

Node file of the CLOCK-DISCRETE v1 parallel plan (`reports/SCCLOCK-design.md` §10). Proves the
frozen statement `CritFPTAS.SCClock.riemann_inv_grid` (`SCClockNodes.lean` l. 62) from the frozen
statement `riemann_inv` (`may_assume`), passed as the hypothesis `H_riemann_inv` appended after the
frozen binders (node-file convention §10.2; signature copied from `scratch/snclock/PlanSigs.lean`).

Frozen statement: for `t > 0`, `0 < ε < 1`, with `t_k = gridT ε k`:
`∑_{k<K} ε/(t + t_k) ≤ ε/t + log((t + t_K)/t)`.

Source: `levels.md` §4.1 (N10), "Continue the clocks up to a fixed `T` … Integrating the resulting
differential inequality bounds the original entropy by `(T/t)^B`"; the discrete clocks run from `t`
and reach `T = t + t_K`.

Proof: termwise `ε/(t + t_k) ≤ ε/(t + kε)` since `kε ≤ t_k` (`gridT_bounds`, first half); then
`H_riemann_inv`; then `log((t + Kε)/t) ≤ log((t + t_K)/t)` by monotonicity of `log`, again from
`Kε ≤ t_K`.

Reused: `CritFPTAS.SCClock.gridT_bounds` (`SCClockGrid`); Mathlib `Finset.sum_le_sum`,
`div_le_div_of_nonneg_left`, `div_le_div_of_nonneg_right`, `Real.log_le_log`.

Hypotheses: only the frozen binders and `H_riemann_inv` (the frozen statement `riemann_inv`, all
binders quantified). The file has no unproved steps.

Names: `N.riemann_inv_grid` follows the plan convention (§10.2, used by the assembly §10.4);
`N.riemann_inv_grid_proof` is the same theorem under the name requested by the node task.
-/

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock

theorem riemann_inv_grid {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1) (K : ℕ)
    (H_riemann_inv : ∀ {t ε : ℝ}, 0 < t → 0 < ε → ∀ (K : ℕ),
      ∑ k ∈ range K, ε / (t + (k : ℝ) * ε) ≤ ε / t + Real.log ((t + (K : ℝ) * ε) / t)) :
    ∑ k ∈ range K, ε / (t + gridT ε k) ≤ ε / t + Real.log ((t + gridT ε K) / t) := by
  have hterm : ∀ k ∈ range K, ε / (t + gridT ε k) ≤ ε / (t + (k : ℝ) * ε) := by
    intro k _
    have hk := (gridT_bounds hε1 k).1
    have hpos : 0 < t + (k : ℝ) * ε := by positivity
    exact div_le_div_of_nonneg_left hε0.le hpos (by linarith)
  have hK := (gridT_bounds hε1 K).1
  have hpos : 0 < (t + (K : ℝ) * ε) / t := by positivity
  have hlog : Real.log ((t + (K : ℝ) * ε) / t) ≤ Real.log ((t + gridT ε K) / t) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_right (by linarith) ht.le)
  calc ∑ k ∈ range K, ε / (t + gridT ε k)
      ≤ ∑ k ∈ range K, ε / (t + (k : ℝ) * ε) := sum_le_sum hterm
    _ ≤ ε / t + Real.log ((t + (K : ℝ) * ε) / t) := H_riemann_inv ht hε0 K
    _ ≤ ε / t + Real.log ((t + gridT ε K) / t) := by linarith

/-- The node theorem under the name requested by the node task (same statement as
`N.riemann_inv_grid`). -/
theorem riemann_inv_grid_proof {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1) (K : ℕ)
    (H_riemann_inv : ∀ {t ε : ℝ}, 0 < t → 0 < ε → ∀ (K : ℕ),
      ∑ k ∈ range K, ε / (t + (k : ℝ) * ε) ≤ ε / t + Real.log ((t + (K : ℝ) * ε) / t)) :
    ∑ k ∈ range K, ε / (t + gridT ε k) ≤ ε / t + Real.log ((t + gridT ε K) / t) :=
  riemann_inv_grid ht hε0 hε1 K H_riemann_inv

end CritFPTAS.SCClock.N

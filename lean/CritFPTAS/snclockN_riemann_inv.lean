import CritFPTAS.SCClockAPI

/-!
# CLOCK-DISCRETE node `riemann_inv` (RIEMANN-LOG, review item 5b)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`, main theorem `riemann_inv` with the binders and conclusion of
the frozen statement `CritFPTAS.SCClock.riemann_inv` (`SCClockNodes.lean:52`) copied verbatim; no
`may_assume` entries, hence no `H_` hypotheses. `riemann_inv_proof` is the same theorem under the name
requested by the prover task.

Proof: telescoping. The shifted step `ε/(t + (k+1)ε) ≤ log(t + (k+1)ε) − log(t + kε)` is
`1 − x⁻¹ ≤ log x` at `x = (t + (k+1)ε)/(t + kε)`; induction gives
`∑_{k<n+1} ε/(t + kε) ≤ ε/t + log(t + nε) − log t`; monotonicity of `log` finishes.

Reuse: Mathlib `Real.one_sub_inv_le_log_of_pos`, `Real.log_div`, `Real.log_le_log`,
`Finset.sum_range_succ`. The induction is adapted from
`CriticalCounting.PrefixDensity.Reversal.harmonic` (`CriticalCounting/HardCore/Forecast/
PrefixReversal.lean:34`, partial sums `∑ a_s/(η + ∑_{t≤s} a_t) ≤ log(η + ∑ a) − log η`), which is the
shifted bound for `a ≡ ε`; it is not imported, to keep the node-file import convention (§10.2) and
not to add the `HardCore.Forecast` closure to the root.
-/

namespace CritFPTAS.SCClock.N

open Finset

/-- One step of the telescoping: `ε/(t + (k+1)ε) ≤ log(t + (k+1)ε) − log(t + kε)`. -/
private lemma riemann_inv_step {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (k : ℕ) :
    ε / (t + ((k : ℝ) + 1) * ε) ≤
      Real.log (t + ((k : ℝ) + 1) * ε) - Real.log (t + (k : ℝ) * ε) := by
  have hx : 0 < t + (k : ℝ) * ε := by positivity
  have hy : 0 < t + ((k : ℝ) + 1) * ε := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', inv_div] at h
  have e : 1 - (t + (k : ℝ) * ε) / (t + ((k : ℝ) + 1) * ε) = ε / (t + ((k : ℝ) + 1) * ε) := by
    rw [eq_div_iff hy.ne', sub_mul, div_mul_cancel₀ _ hy.ne']
    ring
  rw [e] at h
  exact h

/-- The shifted Riemann bound: `∑_{k<n+1} ε/(t + kε) ≤ ε/t + (log(t + nε) − log t)`. -/
private lemma riemann_inv_succ {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (n : ℕ) :
    ∑ k ∈ range (n + 1), ε / (t + (k : ℝ) * ε) ≤
      ε / t + (Real.log (t + (n : ℝ) * ε) - Real.log t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hs := riemann_inv_step ht hε n
    push_cast
    linarith

/-- **RIEMANN, logarithmic form.** For `t > 0` and `ε > 0`:
`∑_{k<K} ε/(t + kε) ≤ ε/t + log((t + Kε)/t)`.

Source: `levels.md` §4.1 (N10), "Integrating the resulting differential inequality bounds the
original entropy by `(T/t)^B` times the expected residual entropy at `T`" (the integral
`∫_t^T B ds/s = B log(T/t)`); `G1-clocks.md` §6 item 7, "Time integrals become Riemann sums". -/
theorem riemann_inv {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (K : ℕ) :
    ∑ k ∈ range K, ε / (t + (k : ℝ) * ε) ≤ ε / t + Real.log ((t + (K : ℝ) * ε) / t) := by
  have hK : 0 < t + (K : ℝ) * ε := by positivity
  rw [Real.log_div hK.ne' ht.ne']
  rcases K with _ | n
  · simpa using (div_pos hε ht).le
  · have h := riemann_inv_succ ht hε n
    have hn : 0 < t + (n : ℝ) * ε := by positivity
    have hle : Real.log (t + (n : ℝ) * ε) ≤ Real.log (t + ((n + 1 : ℕ) : ℝ) * ε) :=
      Real.log_le_log hn (by push_cast; nlinarith)
    linarith

/-- **RIEMANN, logarithmic form** (name requested by the prover task; identical to `riemann_inv`).

Source: `levels.md` §4.1 (N10), "Integrating the resulting differential inequality bounds the
original entropy by `(T/t)^B` times the expected residual entropy at `T`"; `G1-clocks.md` §6 item 7,
"Time integrals become Riemann sums". -/
theorem riemann_inv_proof {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (K : ℕ) :
    ∑ k ∈ range K, ε / (t + (k : ℝ) * ε) ≤ ε / t + Real.log ((t + (K : ℝ) * ε) / t) :=
  riemann_inv ht hε K

end CritFPTAS.SCClock.N

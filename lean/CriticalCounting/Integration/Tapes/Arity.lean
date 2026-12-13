import CriticalCounting.Integration.Tapes.Binary

/-!
# Fixed arity: the exact-Gram baseline and the open arity-reduction step

Context: the paragraph "Fixed-arity Markov integral" of Appendix A of *Critical Ising and
Hard-Core Counting: compact self-contained proof*:

> Proceed by induction on the arity `r` … The Gram entry `E[g_c g_c' | y]` is a Markov integral
> of arity at most `r − 1`: each touched factor loses at least one position, and already
> processed siblings retain their current transition laws. Conditioning on `y` gives a Markov
> forest, by re-rooting at that state if necessary. … Choose `M, ζ^{-1}` as sufficiently large
> fixed exponential powers of `E` and use the inductive oracle for the Gram. There are only `r`
> levels of arity recursion. In particular a binary integral needs just the unary Gram messages.

## Calibration: what the error bounds do and do not show

No cost model is formalized. Without one, the exact Gram matrix `gramTrue` (a finite sum over
all configurations and index vectors, of exponential size) is itself a definable oracle, and it is
`0`-accurate for factors of **any** arity (`exactOracle_accurate`). Hence
`output_exactOracle_error`: the sweep with the exact Gram has error `≤ N/√M` for every arity.
So the error bounds of `Procedure.lean` alone do not distinguish arities; the content of the
paper's arity induction is that the Gram entries can be computed *efficiently*:

* arity `≤ 2`: by unary message passing over the hybrid forest — proved
  (`binOracle_eq_gramTrue` in `Binary.lean`);
* arity `r + 1 ≥ 3`: **open, not stated here.** The paper's step is that each Gram entry is a
  Markov integral of arity `≤ r` on a hybrid forest of the same size with alphabet of size
  `≤ (|σ| + 1) M`, whose factors are the touched factors decoded through the representatives.
  A faithful statement must tie the new forest and factors to the original ones (a bare existence
  statement is trivially true, by taking a one-state forest and a constant factor); it is left for
  a later round together with a cost model, since without one the exact Gram already gives
  `output_exactOracle_error` for every arity.
-/

open Finset

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.Tapes

namespace MarkovForest

variable {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] (T : MarkovForest N σ)
  {M : ℕ} [NeZero M]

/-- The exact Gram oracle: the finite sum `gramTrue` itself (exponential size). -/
noncomputable def exactOracle {K : ℕ} (fs : Fin K → Factor N σ) : GramOracle N σ M :=
  fun t R y b b' => T.gramTrue t R (T.touchedProd fs t) y b b'

theorem exactOracle_accurate {K : ℕ} (fs : Fin K → Factor N σ) :
    T.OracleAccurate fs (T.exactOracle (M := M) fs) 0 := by
  intro t R y
  refine ⟨1, zero_le_one, fun b b' => ?_⟩
  rw [one_mul, exactOracle, sub_self, abs_zero, zero_mul]

/-- **Baseline (any arity).** With the exact Gram matrix as oracle, the sweep has error at most
`N/√M` for factors of any arity. (This shows that, absent a cost model, the arity induction is
about computing the Gram entries efficiently, not about the error.) -/
theorem output_exactOracle_error {K : ℕ} (fs : Fin K → Factor N σ) :
    |T.output (T.exactOracle (M := M) fs) (prodFactors fs) - T.integralFactors fs| ≤
      N / √(M : ℝ) := by
  have h := T.output_error fs (T.exactOracle (M := M) fs) le_rfl (T.exactOracle_accurate fs)
  simp only [mul_zero, Real.sqrt_zero, add_zero] at h
  calc _ ≤ (N : ℝ) * (1 / √(M : ℝ)) := h
    _ = N / √(M : ℝ) := by ring

end MarkovForest

end CriticalCounting.Integration.Tapes

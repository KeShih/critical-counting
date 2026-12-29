import CritFPTAS.IntegDefs
import CritFPTAS.IntegContact

/-!
# Deterministic integration §5: compressing a known product in live second norm (I18)

Source: `proof/integration.md` §5 (lines 126–147).

* `sum_mul_le_sqrt` **(proved leaf)**: the Cauchy–Schwarz step of §5
  `∑ K·a ≤ √(∑ K²)·√(∑ a²)` — applied with `a = |⟨y(P),y(W)⟩|²` it bounds
  `∬ K(P,W)|⟨y,y'⟩|²` by `‖K‖_HS (∬|⟨y,y'⟩|⁴)^{1/2}`.
* `discarded_subspace` **(I18)**: the power-iteration construction of a subspace whose discarded
  covariance has operator norm `≤ γ` (`‖E_{μ_j} y yᵀ‖ ≤ γ`), reached in `≤ 6/γ` directions.
* `compression` **(§5 main node)**: any unit-ball gauge prediction is, to live second-norm error
  `η`, a unit-ball gauge prediction of polynomial width and bit length independent of the input
  width.  (The width/bit bound is the complexity half, deferred to the `TimeM` cost obligation; the
  math node records the error and the ball membership.)
-/

namespace CritFPTAS

open Finset Matrix

/-! ## The Cauchy–Schwarz step of §5 (proved leaf) -/

/-- **§5 Cauchy–Schwarz step** (`proof/integration.md` line 134).  For real `f, g` on a finite
index, `∑ f·g ≤ √(∑ f²)·√(∑ g²)`.  With `f = K` (the polynomial Hilbert–Schmidt kernel) and
`g = |⟨y(P),y(W)⟩|²`, this is the inequality that bounds the discarded integral by
`‖K‖_HS (∬ |⟨y,y'⟩|⁴)^{1/2}`. -/
theorem sum_mul_le_sqrt {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    ∑ i, f i * g i ≤ Real.sqrt (∑ i, f i ^ 2) * Real.sqrt (∑ i, g i ^ 2) := by
  have hcs : (∑ i, f i * g i) ^ 2 ≤ (∑ i, f i ^ 2) * (∑ i, g i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ f g
  calc ∑ i, f i * g i ≤ |∑ i, f i * g i| := le_abs_self _
    _ = Real.sqrt ((∑ i, f i * g i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ i, f i ^ 2) * (∑ i, g i ^ 2)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ i, f i ^ 2) * Real.sqrt (∑ i, g i ^ 2) :=
        Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _) _

/-! ## (I18): the discarded subspace -/

-- `discarded_subspace` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

/-! ## §5: compression in the live second norm -/

-- `compression` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

end CritFPTAS
